import A64Pairs

namespace A64.Data
open Radix

/-- Physical loop trace, including padding and direct branches. -/
abbrev Trace := List (Nat × Nat)

def collect (start pc : Nat) : Trace → Option (List Nat)
  | [] => none
  | (addr,w)::rest => do
    guard (addr == pc && pc % 4 == 0 && pc < M && w < 2^32)
    if w == 0xd503201f then collect start (pc+4) rest
    else if w / 2^26 == 5 then collect start (branchTarget pc (w % 2^26) 26) rest
    else if w &&& 0xff00001f == 0x54000001 then
      guard (rest.isEmpty && branchTarget pc (w / 32 % 2^19) 19 == start)
      return []
    else return w :: (← collect start (pc+4) rest)

def loopWords : Trace → Option (List Nat)
  | [] => none
  | t@((pc,_)::_) => collect pc pc t

inductive Ins where
  | read (d i : Nat)
  | pair (d e i : Nat)
  | field (d a shift width : Nat)
  | mask (d a : Nat) (low : Bool)
  | offset (d a width : Nat)
  | inc (d a : Nat)
  | hist (store : Bool) (d i : Nat) (bytes : Bool)
  | out (d i : Nat)
  deriving DecidableEq, Repr

/-- Element indices are relative to the first source key of this group.
    The live pointer is biased by two or three words for paired loads. -/
def decodeData (n dest w : Nat) : Option Ins := do
  let d := w % 32
  let a := w / 32 % 32
  let b := w / 65536 % 32
  let u := w &&& 0xfffffc00
  let v := w &&& 0xffe0fc00
  let bias := if n == 6 then 3 else 2
  let base := if n == 3 then 12 else 11
  let scratch := fun r => (if n == 1 then 10 else 13) ≤ r ∧ r ≤ 17
  guard (scratch d)
  if w &&& 0xffc00000 == 0xa9400000 then
    let off := w / 32768 % 128
    let e := w / 1024 % 32
    let i := (bias + off) % 128
    guard (a == base && i+1 < n && decide (scratch e) && d != e)
    return .pair d e i
  if u == 0xf9400800 && a == 11 && n == 5 then return .read d 4
  if u == 0xf8418400 && a == 12 && n == 3 then return .read d 2
  if u == 0xf8408400 && a == 9 && n == 1 then return .read d 0
  if u == 0x92402800 then return .field d a 0 11
  if w &&& 0xffc00000 == 0xd3400000 then
    let top := w / 1024 % 64
    let b := w / 65536 % 64
    guard (b ≤ top)
    return .field d a b (top+1-b)
  if v == 0x8a000000 && (b == 23 || b == 26) then return .mask d a (b == 26)
  if u == 0x927d2000 then return .offset d a 9
  if u == 0x927d7c00 then return .offset d a 32
  if u == 0x91000400 then return .inc d a
  if v == 0xf8207800 && a == dest then return .out d b
  if a == 21 && (v == 0xf8207800 || v == 0xf8607800 ||
                  v == 0xf8206800 || v == 0xf8606800) then
    return .hist (w / 2^22 % 2 == 0) d b (w / 4096 % 2 == 0)
  none

def latch : Nat → List Nat
  | 1 => [0xf1000508]
  | 3 => [0x91000d29,0xeb09017f]
  | n => [0xd100014a + n*1024,0x9100016b + 8*n*1024,0xeb0a019f]

def decodeBlock (n dest : Nat) (t : Trace) : Option (List Ins) := do
  let words ← loopWords t
  let k := words.length - (latch n).length
  guard (words.drop k == latch n)
  (words.take k).mapM (decodeData n dest)

abbrev Buffers := Buffer × Buffer
abbrev Frame := (Nat → Nat) × Buffers

def stepData (src : Buffer) (m : Word) (s : Frame) : Ins → Frame
  | .read d i => (put s.1 d (src i), s.2)
  | .pair d e i => (put (put s.1 d (src i)) e (src (i+1)), s.2)
  | .field d a k width => (put s.1 d (s.1 a / 2^k % 2^width), s.2)
  | .mask d a low =>
    let x := (BitVec.ofNat 64 (s.1 a) &&& m).toNat
    (put s.1 d (if low then x % 2^32 else x), s.2)
  | .offset d a width => (put s.1 d (s.1 a / 8 % 2^width * 8), s.2)
  | .inc d a => (put s.1 d ((s.1 a + 1) % M), s.2)
  | .hist store d i bytes =>
    let j := if bytes then s.1 i / 8 else s.1 i
    if store then (s.1, put s.2.1 j (s.1 d), s.2.2)
    else (put s.1 d (s.2.1 j), s.2)
  | .out d i => (s.1, s.2.1, put s.2.2 (s.1 i) (s.1 d))

def executeWith (initial : Buffer) (ops : List Ins) (src : Buffer) (m : Word) (s : Buffers) :=
  (ops.foldl (stepData src m) (initial,s)).2

def execute := executeWith (fun _ => 0)

def digit (stage : Nat) (m : Word) (x : Nat) :=
  let y := (BitVec.ofNat 64 x &&& m).toNat
  match stage with
  | 5 => (x / 2^52 % 2^12 / 8 % 2^9 * 8) / 8
  | 6 => y % 2^32
  | 7 => (y / 2^29 % 2^35 / 8 % 2^32 * 8) / 8
  | i => x / 2^(11*i) % 2^11

def update (write : Bool) (d : Nat → Nat) (s : Buffers) (x : Nat) : Buffers :=
  let j := d x
  let pos := s.1 j
  (put s.1 j ((pos+1)%M), if write then put s.2 pos x else s.2)

def groupStep (write : Bool) (d : Nat → Nat) (src : Buffer) (s : Buffers) : Nat → Buffers
  | 0 => s
  | n+1 => update write d (groupStep write d src s n) (src n)

def Correct (stage n : Nat) (write : Bool) (ops : List Ins) : Prop :=
  ∀ (src : Buffer) (m : Word) (s : Buffers) (initial : Buffer),
    executeWith initial ops src m s = groupStep write (digit stage m) src s n
end A64.Data
