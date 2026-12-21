import A64Failure

namespace A64.ISA.Mesh
open Closure

/-- A slice of [u32; 3] has a byte stride of twelve. Word memory uses
    little-endian halves, including for pointers aligned to four bytes. -/
def read32 (s : S) (a : Nat) :=
  s.read (a/8*8) / 2^(8*(a%8)) % 2^32

def row (s : S) (a : Nat) : Triangle :=
  (⟨read32 s a,Nat.mod_lt _ (by decide)⟩,
   ⟨read32 s (a+4),Nat.mod_lt _ (by decide)⟩,
   ⟨read32 s (a+8),Nat.mod_lt _ (by decide)⟩)

def limit := (2^63-1)/24

structure Slice (s : S) (ptr : Nat) (tris : List Triangle) : Prop where
  aligned : ptr%4 = 0
  bound : ptr+tris.length*12 ≤ M
  cells : ∀ i : Fin tris.length, row s (ptr+i.val*12) = tris[i]

theorem lane (s : S) (a : Nat) (aligned : a%4 = 0) :
    read32 s a = if a%8 = 0 then s.read a % 2^32 else s.read (a-4) / 2^32 % 2^32 := by
  unfold read32
  by_cases h : a%8 = 0
  · simp [h,show a/8*8 = a by omega]
  simp [show a%8 = 4 by omega,show a/8*8 = a-4 by omega]

theorem address {s : S} {ptr : Nat} {tris : List Triangle} (h : Slice s ptr tris)
    (i : Fin tris.length) (j : Fin 3) :
    let a := ptr+i.val*12+j.val*4
    ptr ≤ a ∧ a+4 ≤ ptr+tris.length*12 ∧ a%4 = 0 ∧ a+4 ≤ M := by
  have := h.aligned
  have := h.bound
  dsimp;omega

def stores : List Op :=
  [.pair 22 21 31 (M-48) 3 false false,.pair 20 19 31 16 2 false false,
   .pair 29 30 31 32 2 false false]

def push (s : S) := stores.foldl applyOp s

structure Stack (s : S) : Prop where
  room : 48 ≤ s.sp
  cap : s.sp < M
  aligned : s.sp%16 = 0

def Disjoint (s : S) (ptr n : Nat) :=
  n = 0 ∨ ptr+n*12 ≤ s.sp-48 ∨ s.sp ≤ ptr

structure Frame (s t : S) : Prop where
  sp : t.sp = s.sp-48
  aligned : t.sp%16 = 0
  slots : [0,8,16,24,32,40].map (fun off => t.read (t.sp+off)) =
    [22,21,20,19,29,30].map s.get
  outside : ∀ a, a < M → (a < s.sp-48 ∨ s.sp ≤ a) → t.read a = s.read a

theorem saved (s : S) (stack : Stack s) : Frame s (push s) := by
  obtain ⟨room,cap,aligned⟩ := stack
  let base := s.sp-48
  have off : (s.sp+(M-48))%M = base := by
    rw [show s.sp+(M-48) = base+M by unfold base M at *;omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (by unfold base;omega)]
  have add (i : Nat) (hi : i ≤ 48) : (base+i)%M = base+i :=
    Nat.mod_eq_of_lt (by unfold base;omega)
  have norm : base%M = base := add 0 (by decide)
  have sp : (push s).sp = base := by
    simp [push,stores,applyOp,S.ptr,S.write,S.base,off,norm]
  constructor
  · exact sp
  · rw [sp];unfold base;omega
  · simp [sp,push,stores,applyOp,S.write,S.ptr,S.get,S.base,S.read,off,norm,Nat.add_assoc,
      add 8 (by decide),add 16 (by decide),add 24 (by decide),add 32 (by decide),
      add 40 (by decide),Bank.retrieve]
  · intro a small sep
    have low : a < base ∨ base+48 ≤ a := by unfold base;omega
    simp (disch := omega) [push,stores,applyOp,S.write,S.ptr,S.base,S.read,off,norm,Nat.add_assoc,
      add 8 (by decide),add 16 (by decide),add 24 (by decide),add 32 (by decide),
      add 40 (by decide),Bank.retrieve,Nat.mod_eq_of_lt small,if_neg]

theorem Frame.slice {s t : S} {ptr : Nat} {tris : List Triangle} (f : Frame s t)
    (stack : Stack s) (h : Slice s ptr tris) (sep : Disjoint s ptr tris.length) :
    Slice t ptr tris := by
  refine ⟨h.aligned,h.bound,?_⟩
  intro i
  have same (j : Fin 3) : read32 t (ptr+i.val*12+j.val*4) = read32 s (ptr+i.val*12+j.val*4) := by
    have := address h i j
    have := stack.aligned
    have := stack.room
    unfold Disjoint at sep
    unfold read32
    rw [f.outside _ (by omega) (by omega)]
  rw [← h.cells i]
  unfold row
  exact Prod.ext (Fin.ext (same 0)) (Prod.ext (Fin.ext (same 1)) (Fin.ext (same 2)))

/-- A physical save fragment may contain padding, but no control transfer. -/
def Saves (p : Program) (b : Piece) :=
  b.pc < M ∧ block p b.body.length b.pc = some b.body ∧
  padded b.body = stores ∧ b.body.all frameOp = true

theorem save_run {p : Program} {b : Piece} (v : Saves p b) (s : S)
    (pc : s.pc = b.pc) (live : s.trap = false) :
    steps p b.body.length s = some (withPC (push s) b.endPC) := by
  have raw := v.2.1
  rw [← pc] at raw
  have pad := pad_eq b.body s s.pc (by rw [pc];exact v.1) (List.all_eq_true.mp v.2.2.2)
  rw [v.2.2.1] at pad
  have path := simulate p _ s _ live raw
  change b.body.foldl applyOp s = _ at pad
  rw [path,pad,pc];rfl
end A64.ISA.Mesh
