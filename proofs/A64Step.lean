import A64Shell

/- Executable small steps for the integer, pair and vector instructions used
   by the linked image. Code is immutable. Data cells are aligned words
   indexed by byte address. Unsupported words have no successor. -/
namespace A64.ISA

structure Bank where
  cells : Std.HashMap Nat Nat := {}

def Bank.insert (b : Bank) (a v : Nat) : Bank := ⟨b.cells.insert a v⟩
def Bank.get (b : Bank) (a : Nat) := b.cells[a]?.getD 0

theorem Bank.retrieve (b : Bank) (a v i : Nat) :
    (b.insert a v).get i = if a = i then v else b.get i := by
  by_cases eq : a = i <;> simp [Bank.insert, Bank.get, Std.HashMap.getElem?_insert, eq]
abbrev Vec := Nat × Nat

structure Flags where
  n : Bool := false
  z : Bool := false
  c : Bool := false
  v : Bool := false
  deriving DecidableEq, Repr

def minus (a b : Nat) := (a+M-b)%M

def cmp (a b : Nat) : Flags :=
  let sign := fun x : Nat => decide (2^63 ≤ x)
  let neg := sign (minus a b)
  ⟨neg,a == b,decide (b ≤ a),sign a != sign b && sign a != neg⟩

def cond (f : Flags) (i : Nat) : Bool :=
  let b := match i / 2 with
    | 0 => f.z
    | 1 => f.c
    | 2 => f.n
    | 3 => f.v
    | 4 => f.c && !f.z
    | 5 => f.n == f.v
    | 6 => f.n == f.v && !f.z
    | _ => true
  if i%2 == 1 && i != 15 then !b else b

structure S where
  pc : Nat
  sp : Nat
  x : Bank := {}
  q : Std.HashMap Nat Vec := {}
  flags : Flags := {}
  ram : Bank := {}
  calls : List Data.Call := []
  trap : Bool := false

def S.get (s : S) (i : Nat) := if i = 31 then 0 else s.x.get i
def S.base (s : S) (i : Nat) := if i = 31 then s.sp else s.get i
def S.vec (s : S) (i : Nat) := s.q[i]?.getD (0,0)
def S.put (s : S) (d v : Nat) :=
  if d = 31 then s else {s with x := s.x.insert d (v%M)}
def S.ptr (s : S) (d v : Nat) :=
  if d = 31 then {s with sp := v%M} else s.put d v
def S.vput (s : S) (d : Nat) (v : Vec) := {s with q := s.q.insert d v}
def S.read (s : S) (a : Nat) := s.ram.get (a%M)
def S.write (s : S) (a v : Nat) := {s with ram := s.ram.insert (a%M) v}

inductive Op where
  | nop | brk
  | branch (target : Nat) (link : Bool)
  | test (target cc : Nat)
  | zero (target a : Nat)
  | nonzero (target a : Nat)
  | load32 (d a off : Nat)
  | pair32 (d e a : Nat)
  | cmp32 (a b : Nat)
  | orShift (d a b shift : Nat)
  | bitSet (target a bit : Nat)
  | top16 (d v : Nat)
  | ccmpImm (a imm cc fallback : Nat)
  | ret (a : Nat)
  | literal (d v : Nat)
  | low16 (d v : Nat)
  | field (d a shift width : Nat)
  | left (d a shift : Nat)
  | mask (d a v : Nat)
  | logic (d a b kind : Nat)
  | plus (d a b shift : Nat)
  | addImm (d a v : Nat)
  | sub (d a b : Nat) (imm flags : Bool)
  | ccmp (a b cc fallback : Nat)
  | select (d a b cc : Nat) (inc : Bool)
  | high (d a b : Nat)
  | msub (d a b c : Nat)
  | pair (d e a off mode : Nat) (load vector : Bool)
  | mem (d a offset scale : Nat) (reg post load : Bool)
  | splat (d v : Nat)
  | vlogic (d a b : Nat) (union wide : Bool)
  | extract (d a b : Nat)
  | fmov (d a : Nat)
  deriving DecidableEq, Repr

def signedOff (v bits unit : Nat) :=
  if v < 2^(bits-1) then v*unit else M-(2^bits-v)*unit

def decode (pc w : Nat) : Option Op := do
  guard (w < 2^32)
  let d := w%32
  let a := w/32%32
  let b := w/65536%32
  let k := w/1024%64
  let t := k%32
  let u := w &&& 0xffc00000
  let v := w &&& 0xffe0fc00
  let hi := w &&& 0xffe00000
  let imm := w/1024%4096
  let cc := w/4096%16
  let dest := branchTarget pc (w/32%2^19) 19
  if w == 0xd503201f then return .nop
  if w &&& 0xffe0001f == 0xd4200000 then return .brk
  if w/2^26 == 5 || w/2^26 == 37 then return .branch (branchTarget pc (w%2^26) 26) (w/2^26 == 37)
  if w &&& 0xff000010 == 0x54000000 then return .test dest d
  if w/2^24 == 0xb5 then return .nonzero dest d
  if u == 0xb9400000 then return .load32 d a (imm*4)
  if w &&& 0xffff8000 == 0x29400000 && d != t then return .pair32 d t a
  if w &&& 0xffe0fc1f == 0x6b00001f then return .cmp32 a b
  if hi == 0xaa000000 && k != 0 then return .orShift d a b k
  if u == 0xf9000000 then return .mem d a (imm*8) 1 false false false
  if w &&& 0xffe00c00 == 0xf8000000 then
    return .mem d a (signedOff (w/4096%512) 9 1) 1 false false false
  if w/2^24 == 0xb4 then return .zero dest d
  if w &&& 0x7f000000 == 0x37000000 then
    return .bitSet (branchTarget pc (w/32%2^14) 14) d (w/2^19%32 + w/2^31*32)
  if w &&& 0xfffffc1f == 0xd65f0000 then return .ret a
  let lit := w/32%65536
  if hi == 0xd2800000 || hi == 0x52800000 then return .literal d lit
  if hi == 0x92800000 then return .literal d (M-1-lit)
  if hi == 0xf2e00000 then return .top16 d lit
  if w &&& 0xffffffe0 == 0xb200f3e0 then return .literal d 0x5555555555555555
  if w &&& 0xffff0fe0 == 0x1a9f07e0 then return .select d 31 31 cc true
  if w &&& 0xffe00c10 == 0xfa400800 then return .ccmpImm a b cc (w%16)
  if hi == 0xf2800000 then return .low16 d lit
  if w &&& 0xffffffe0 == 0xb201f3e0 then return .literal d 0xaaaaaaaaaaaaaaaa
  if w &&& 0xffffffe0 == 0xb202e7e0 then return .literal d 0xcccccccccccccccc
  if u == 0xd3400000 then
    let r := w/65536%64
    if r ≤ k then return .field d a r (k+1-r)
    if k+1 == r then return .left d a (64-r)
    none
  match w &&& 0xfffffc00 with
  | 0x927df000 => return .mask d a (M-8)
  | 0x92402800 => return .mask d a 2047
  | 0x927d2000 => return .mask d a 4088
  | 0x927d7c00 => return .mask d a 0x7fffffff8
  | _ => pure ()
  if v == 0x8a000000 then return .logic d a b 0
  if v == 0xaa000000 then return .logic d a b 1
  if v == 0xca000000 then return .logic d a b 2
  if v == 0x2a000000 then return .logic d a b 3
  if hi == 0x8b000000 then return .plus d a b k
  if u == 0x91000000 then return .addImm d a imm
  if v == 0xcb000000 || v == 0xeb000000 then return .sub d a b false (v == 0xeb000000)
  if u == 0xd1000000 || u == 0xf1000000 || u == 0xf1400000 then
    return .sub d a (if u == 0xf1400000 then imm*4096 else imm) true (u != 0xd1000000)
  if w &&& 0xffe00c10 == 0xfa400000 then return .ccmp a b cc d
  if w &&& 0xffe00800 == 0x9a800000 then return .select d a b cc (k%2 == 1)
  if v == 0x9bc07c00 then return .high d a b
  if w &&& 0xffe08000 == 0x9b008000 then return .msub d a b t
  if [0xa9800000,0xa9000000,0xa9400000,0xa8c00000,0xad400000,0xacc00000].contains u then
    let vec := u == 0xad400000 || u == 0xacc00000
    let mode := w/2^23%4
    let load := w/2^22%2 == 1
    guard ((!load || d != t) && (vec || mode == 2 || a == 31 || (a != d && a != t)))
    return .pair d t a (signedOff (w/32768%128) 7 (if vec then 16 else 8)) mode load vec
  if [0xf8607800,0xf8606800,0xf8207800,0xf8206800].contains v then
    return .mem d a b (if k/4%2 == 1 then 8 else 1) true false (w/2^22%2 == 1)
  if u == 0xf9400000 then return .mem d a (imm*8) 1 false false true
  if w &&& 0xffe00c00 == 0xf8400400 && (a != d || a == 31) then
    return .mem d a (signedOff (w/4096%512) 9 1) 1 false true true
  if w &&& 0xffffffe0 == 0x6f07e7e0 then return .splat d (M-1)
  if w &&& 0xffffffe0 == 0x6f00e400 then return .splat d 0
  if [0x4ea01c00,0x4e201c00,0x0ea01c00,0x0e201c00].contains v then
    return .vlogic d a b (w/2^23%2 == 1) (w/2^30%2 == 1)
  if v == 0x6e004000 then return .extract d a b
  if w &&& 0xfffffc00 == 0x9e660000 then return .fmov d a
  none

def flagsOf (n : Nat) : Flags :=
  ⟨n.testBit 3, n.testBit 2, n.testBit 1, n.testBit 0⟩

/-- Little-endian view for four-byte aligned loads. -/
def S.word32 (s : S) (a : Nat) :=
  s.read (a/8*8) / 2^(8*(a%8)) % 2^32

def cmp32 (x y : Nat) : Flags :=
  let a := x%2^32
  let b := y%2^32
  let sign := fun n : Nat => decide (2^31 ≤ n)
  let neg := sign ((a+2^32-b)%2^32)
  ⟨neg,a == b,decide (b ≤ a),sign a != sign b && sign a != neg⟩

def applyOp (s : S) (op : Op) : S :=
  let r := {s with pc := (s.pc+4)%M}
  match op with
  | .nop => r
  | .brk => {s with trap := true}
  | .branch dst link =>
    let t := if link then r.put 30 r.pc else r
    {t with pc := dst}
  | .test dst cc => if cond s.flags cc then {r with pc := dst} else r
  | .zero dst a => if s.get a == 0 then {r with pc := dst} else r
  | .nonzero dst a => if s.get a = 0 then r else {r with pc := dst}
  | .load32 d a off => r.put d (s.word32 (s.base a + off))
  | .pair32 d e a => (r.put d (s.word32 (s.base a))).put e (s.word32 (s.base a + 4))
  | .cmp32 a b => {r with flags := cmp32 (s.get a) (s.get b)}
  | .orShift d a b k => r.put d (s.get a ||| (s.get b * 2^k))
  | .bitSet dst a bit => if (s.get a).testBit bit then {r with pc := dst} else r
  | .top16 d v => r.put d (s.get d % 2^48 + v*2^48)
  | .ccmpImm a v cc f => {r with flags := if cond s.flags cc then cmp (s.get a) v else flagsOf f}
  | .ret a => {r with pc := s.get a}
  | .literal d v => r.put d v
  | .low16 d v => r.put d (s.get d / 65536 * 65536 + v)
  | .field d a shift width => r.put d (s.get a / 2^shift % 2^width)
  | .left d a shift => r.put d (s.get a * 2^shift)
  | .mask d a v => r.put d (s.get a &&& v)
  | .logic d a b kind =>
    let x := s.get a
    let y := s.get b
    r.put d (match kind with
      | 0 => x &&& y
      | 1 => x ||| y
      | 2 => x ^^^ y
      | _ => (x ||| y) % 2^32)
  | .plus d a b shift => r.put d (s.get a + s.get b * 2^shift)
  | .addImm d a v => r.ptr d (s.base a + v)
  | .sub d a b imm flags =>
    let x := if imm then s.base a else s.get a
    let y := if imm then b else s.get b
    let t := if flags then {r with flags := cmp x y} else r
    if imm && !flags then t.ptr d (minus x y) else t.put d (minus x y)
  | .ccmp a b cc f => {r with flags := if cond s.flags cc then cmp (s.get a) (s.get b) else flagsOf f}
  | .select d a b cc inc => r.put d (if cond s.flags cc then s.get a else s.get b + inc.toNat)
  | .high d a b => r.put d (s.get a * s.get b / M)
  | .msub d a b c => r.put d (minus (s.get c) (s.get a * s.get b % M))
  | .pair d e a off mode load vec =>
    let base := s.base a
    let sum := (base+off)%M
    let p := if mode = 1 then base else sum
    let t := if vec then
        (r.vput d (s.read p,s.read (p+8))).vput e (s.read (p+16),s.read (p+24))
      else if load then (r.put d (s.read p)).put e (s.read (p+8))
      else (r.write p (s.get d)).write (p+8) (s.get e)
    if mode = 2 then t else t.ptr a sum
  | .mem d a off scale reg post load =>
    let base := s.base a
    let sum := base + (if reg then s.get off else off)*scale
    let p := if post then base else sum
    let t := if load then r.put d (s.read p) else r.write p (s.get d)
    if post then t.ptr a sum else t
  | .splat d v => r.vput d (v,v)
  | .vlogic d a b union wide =>
    let f := fun x y : Nat => if union then x ||| y else x &&& y
    r.vput d (f (s.vec a).1 (s.vec b).1, if wide then f (s.vec a).2 (s.vec b).2 else 0)
  | .extract d a b => r.vput d ((s.vec a).2,(s.vec b).1)
  | .fmov d a => r.put d (s.vec a).1

end A64.ISA
