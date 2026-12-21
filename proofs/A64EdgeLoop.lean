import A64EdgeStep
namespace A64.ISA.Mesh
open Closure

def fill (m : Bank) (a : Nat) : List Nat → Bank
  | [] => m
  | x::xs => fill (m.insert a x) (a+8) xs

theorem fill_outside (m : Bank) (a j : Nat) (xs : List Nat)
    (h : j < a ∨ a+xs.length*8 ≤ j) : (fill m a xs).get j = m.get j := by
  induction xs generalizing m a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons] at h
    rw [fill,ih _ _ (by omega),Bank.retrieve,if_neg (by omega)]

theorem fill_at (m : Bank) (a : Nat) (xs : List Nat) (i : Fin xs.length) :
    (fill m a xs).get (a+i.val*8) = xs[i] := by
  induction xs generalizing m a with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    cases i using Fin.cases with
    | zero => simp [fill,fill_outside _ (a+8) a _ (Or.inl (by omega)),Bank.retrieve]
    | succ i =>
      rw [fill,show a+i.succ.val*8 = a+8+i.val*8 by simp;omega]
      exact ih _ _ i

theorem edges_len (xs : List Triangle) : (edges xs).length = xs.length*3 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [edges] at *;omega

theorem filled {s t : S} {a : Nat} {xs : List Triangle}
    (cap : a+xs.length*24 < M) (h : t.ram = fill s.ram a (edges xs)) :
    Data.array t.read a (xs.length*3) = edges xs ∧
    ∀ j, j < M → (j < a ∨ a+xs.length*24 ≤ j) → t.read j = s.read j := by
  constructor
  · rw [← edges_len,Data.array]
    apply List.ext_getElem
    · simp
    intro i hi hi'
    simp only [List.getElem_ofFn,S.read,h]
    have := edges_len xs
    rw [Nat.mod_eq_of_lt (by omega)]
    exact fill_at _ _ _ ⟨i,hi'⟩
  · intro j hj out
    simp only [S.read,h,Nat.mod_eq_of_lt hj]
    apply fill_outside
    rw [edges_len];omega

theorem preserve_word (s t : S) (a j x y z : Nat)
    (h : t.ram = (triple s a x y z).ram) (cap : a+24 < M) (align : a%8 = 0)
    (small : j < M) (outside : j < a ∨ a+24 ≤ j) : t.word32 j = s.word32 j := by
  have m : j/8*8 < M := by omega
  simp [S.word32,S.read,h,triple,S.write,Nat.mod_eq_of_lt m,
    Nat.mod_eq_of_lt (show a < M by omega),Nat.mod_eq_of_lt (show a+8 < M by omega),
    Nat.mod_eq_of_lt (show a+16 < M by omega),Bank.retrieve,
    show a ≠ j/8*8 by omega,show a+8 ≠ j/8*8 by omega,show a+16 ≠ j/8*8 by omega]

theorem tailSlice (s t : S) (src a x y z : Nat) (q : Triangle) (xs : List Triangle)
    (h : t.ram = (triple s a x y z).ram) (cap : a+24 < M) (align : a%8 = 0)
    (data : Slice s src (q::xs)) (sep : Apart src ((q::xs).length*12) a 24) :
    Slice t (src+12) xs := by
  have len := data.bound
  unfold Apart at sep
  simp only [List.length_cons] at len sep
  refine ⟨by have := data.aligned;omega,by omega,?_⟩
  intro i
  have cell := data.cells ⟨i.val+1,by simp⟩
  rw [show src+12+i.val*12 = src+(i.val+1)*12 by omega]
  have w := fun j => preserve_word s t a j x y z h cap align
  unfold row
  generalize hk : src+(i.val+1)*12 = k
  simp only [show read32 = S.word32 from rfl,w k (by omega) (by omega),
    w (k+4) (by omega) (by omega),w (k+8) (by omega) (by omega)]
  subst k;exact cell

theorem buildEdges (p : Program) (b : EdgeCode) (v : b.Valid p) (s : S)
    (pc : s.pc = b.check.pc) (live : s.trap = false) (i a src : Nat)
    (xs : List Triangle) (ne : xs ≠ []) (idx : s.get 12 = i) (ptr : s.get 9 = a+8)
    (num : s.get 8 = xs.length) (srcEq : s.get 10+i*4 = src)
    (size : s.get 20 = i+xs.length*3) (lim : s.get 20 < M)
    (data : Slice s src xs) (cap : a+xs.length*24 < M) (align : a%8 = 0)
    (sep : Apart src (xs.length*12) a (xs.length*24)) :
    ∃ t, Runs p s t ∧ Fixed s t ∧ t.pc = b.ca.next ∧
      t.ram = fill s.ram a (edges xs) ∧ t.get 8 = 0 ∧
      t.get 11+3 = s.get 20 ∧ t.get 12 = s.get 20 := by
  induction xs generalizing s i a src with
  | nil => contradiction
  | cons x xs ih =>
    have len := data.bound
    unfold Apart at sep
    simp only [List.length_cons] at len cap size sep num
    obtain ⟨u,run,k,loc,mem,left,addr,prev,next⟩ :=
      iterate p b v s pc live i a src xs.length idx ptr num (by omega) srcEq
        (by omega) (by omega) (by omega) lim align (by unfold Apart;omega)
    have tail := tailSlice s u src a _ _ _ x xs mem (by omega) align data (by unfold Apart;simp only [List.length_cons];omega)
    have update : fill s.ram a (edges (x::xs)) = fill u.ram (a+24) (edges xs) := by
      have cell : row s src = x := data.cells ⟨0,by simp⟩
      rw [← cell]
      simp only [triple,S.write,Nat.mod_eq_of_lt (show a < M by omega),
        Nat.mod_eq_of_lt (show a+8 < M by omega),Nat.mod_eq_of_lt (show a+16 < M by omega)] at mem
      rw [mem]
      rfl
    rw [update]
    have total := k.regs 20 (by decide)
    by_cases z : xs = []
    · subst xs
      simp only [List.length_nil] at size left loc
      exact ⟨u,run,k,by simpa using loc,rfl,left,by omega,by omega⟩
    · have pos : xs.length ≠ 0 := by simpa using z
      rw [if_neg (by omega)] at loc
      obtain ⟨t,path,kt,pt,mt,lt,it,jt⟩ :=
        ih u loc k.live (i+3) (a+24) (src+12) z next
          (by rw [addr,Nat.mod_eq_of_lt (by omega)]) left
          (by rw [k.regs 10 (by decide)];omega) (by omega) (by omega) tail (by omega)
          (by omega) (by unfold Apart;omega)
      exact ⟨t,run.thenRun path,k.comp kt,pt,mt,lt,it.trans total,jt.trans total⟩

end A64.ISA.Mesh
