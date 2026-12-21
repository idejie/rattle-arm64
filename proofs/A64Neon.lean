import A64Groups
namespace A64.Data
open Radix

abbrev Pair := Word × Word
abbrev Vectors := Nat → Pair

def merge (a b : Pair) : Pair := (a.1 ||| b.1, a.2 &&& b.2)
def one (x : Nat) : Pair := (BitVec.ofNat 64 x, BitVec.ofNat 64 x)
def seed : Vectors := fun i => if i == 1 || i ≥ 5 then (0,0) else (-1,-1)

def vor (a b : Pair) : Pair := (a.1 ||| b.1, a.2 ||| b.2)
def vand (a b : Pair) : Pair := (a.1 &&& b.1, a.2 &&& b.2)

/-- The two LDP Q pairs address consecutive keys at offsets -32 and 0
    from the biased pointer. The second pair advances it by 64 bytes. -/
def vectorStep (src : Buffer) (v : Vectors) (w : Nat) : Vectors :=
  let d := w % 32
  let a := w / 32 % 32
  let b := w / 65536 % 32
  let load := fun i => ((one (src i)).1, (one (src (i+1))).1)
  let opcode := w &&& 0xffe0fc00
  fun i =>
    if w == 0xad7f4530 then
      if i == 16 then load 0 else if i == 17 then load 2 else v i
    else if w == 0xacc24d32 then
      if i == 18 then load 4 else if i == 19 then load 6 else v i
    else if i != d then v i
    else if opcode == 0x4ea01c00 then vor (v a) (v b)
    else if opcode == 0x4e201c00 then vand (v a) (v b)
    else if w == 0x6e014025 || w == 0x6e004001 then ((v a).2,(v a).1)
    else if opcode == 0x0ea01c00 then ((v a).1 ||| (v b).1,0)
    else if opcode == 0x0e201c00 then ((v a).1 &&& (v b).1,0)
    else v i

def vectorBody := [0xad7f4530,0x4ea11e01,0x4ea51e25,0xacc24d32,0x4ea61e46,
  0x4ea71e67,0x4e201e00,0x4e221e22,0x4e231e43,0x4e241e64]

def horizontal := [0x4ea11ca1,0x4ea11cc1,0x4ea11ce1,0x6e014025,0x0ea51c21,0x9e660035,
  0x4e201c40,0x4e201c60,0x4e201c80,0x6e004001,0x0e211c00,0x9e660017]

def scalarBody := [0xf840850a,0xaa150155,0x8a170157,0xf1000529]

def VectorCode (bulk tail : Trace) (finish : List Nat) : Prop :=
  loopWords bulk = some (vectorBody ++ [0xf100214a]) ∧
  loopWords tail = some scalarBody ∧ finish = horizontal

def reduceWith (ops : List Nat) (v : Vectors) : Pair :=
  let first := (ops.take 5).foldl (vectorStep (fun _ => 0)) v
  let last := ((ops.drop 6).take 5).foldl (vectorStep (fun _ => 0)) first
  ((first 1).1, (last 0).1)

def reduce := reduceWith horizontal

def groupWith (ops : List Nat) (v : Vectors) (src : Buffer) := ops.foldl (vectorStep src) v
def vectorGroup := groupWith vectorBody

theorem reduce_eq (v : Vectors) :
    reduce v = (let a := vor (v 7) (vor (v 6) (vor (v 5) (v 1)))
                let b := vand (v 4) (vand (v 3) (vand (v 2) (v 0)))
                (a.1 ||| a.2, b.1 &&& b.2)) := by rfl

theorem group_reduce (v : Vectors) (src : Buffer) :
    reduce (vectorGroup v src) =
      merge (merge (merge (merge (merge (merge (merge (merge (reduce v)
        (one (src 0))) (one (src 1))) (one (src 2))) (one (src 3)))
        (one (src 4))) (one (src 5))) (one (src 6))) (one (src 7)) := by
  rw [reduce_eq, reduce_eq]
  simp only [vectorGroup, groupWith, vectorBody, List.foldl_cons, List.foldl_nil, vectorStep,
    vor, vand, merge, one]
  simp
  constructor <;> ac_rfl

theorem merge_comm (a b : Pair) : merge a b = merge b a := by
  simp only [merge]; congr 1 <;> ac_rfl

theorem merge_assoc (a b c : Pair) : merge (merge a b) c = merge a (merge b c) := by
  simp only [merge]; congr 1 <;> ac_rfl

theorem merge_empty (a : Pair) : merge a (measure []) = a := by
  unfold merge Radix.measure
  have all (x : Word) : x &&& -1 = x := by bv_decide
  rw [all]; simp

def scalarStep (ops : List Nat) (x : Nat) (s : Pair) : Pair :=
  let u := if ops[1]? == some 0xaa150155 then (one x).1 ||| s.1 else s.1
  let c := if ops[2]? == some 0x8a170157 then (one x).2 &&& s.2 else s.2
  (u,c)

def scalar (ops : List Nat) (s : Pair) : List Nat → Pair
  | [] => s
  | x::xs => scalar ops (scalarStep ops x s) xs

theorem cons_measure (x : Nat) (xs : List Nat) :
    measure (x::xs) = merge (one x) (measure xs) := merge_comm (Radix.measure xs) (one x)

theorem scalar_eq (s : Pair) (xs : List Nat) : scalar scalarBody s xs = merge s (measure xs) := by
  induction xs generalizing s with
  | nil => exact (merge_empty s).symm
  | cons x xs ih => rw [scalar, ih, show scalarStep scalarBody x s = merge (one x) s by rfl,
                        merge_comm (one x), merge_assoc, cons_measure]

def measureLoop (body finish tailOps : List Nat) (v : Vectors) : List Nat → Pair
  | a::b::c::d::e::f::g::h::xs =>
      measureLoop body finish tailOps (groupWith body v (source [a,b,c,d,e,f,g,h])) xs
  | tail => scalar tailOps (reduceWith finish v) tail

theorem measureLoop_eq (v : Vectors) (xs : List Nat) :
    measureLoop vectorBody horizontal scalarBody v xs = merge (reduce v) (measure xs) := by
  induction v, xs using measureLoop.induct vectorBody with
  | case1 v a b c d e f g h xs ih =>
    rw [measureLoop, ih]
    change merge (reduce (vectorGroup v _)) _ = _
    rw [group_reduce]
    simp [cons_measure, merge_assoc, source]
  | case2 v tail small => rw [measureLoop, scalar_eq] <;> first | rfl | assumption

theorem measure_eq (xs : List Nat) : measureLoop vectorBody horizontal scalarBody seed xs = measure xs := by
  rw [measureLoop_eq, show reduce seed = measure [] by decide, merge_comm, merge_empty]

def linkedMeasure (bulk tail : Trace) (finish : List Nat) :=
  measureLoop ((loopWords bulk).getD []).dropLast finish ((loopWords tail).getD []) seed

theorem linked_measure_eq (bulk tail : Trace) (finish : List Nat)
    (h : VectorCode bulk tail finish) (xs : List Nat) :
    linkedMeasure bulk tail finish xs = Radix.measure xs := by
  unfold linkedMeasure
  rw [h.1, h.2.1, h.2.2]
  exact measure_eq xs
end A64.Data
