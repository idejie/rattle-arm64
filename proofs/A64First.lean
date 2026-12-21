import A64Chain
namespace A64.ISA.Pass
open A64.Data Radix Count

def firstOps (a : Nat) := (six a).drop 1

theorem divFirst (a : Nat) (wa : a = 23 ∨ a = 24) (s : S) (zero : s.get 10 = 0) (x : Nat) (h : s.get a = x) (cap : x < M) : let u := ((firstOps a).take 5).foldl applyOp s
               u.get 8 = x/6 ∧ u.get 9 = 6 ∧ u.get 10 = 0 ∧ u.trap = s.trap ∧
                u.ram = s.ram ∧ ∀ i, 11 ≤ i → u.get i = s.get i := by
    have div := hi6 x cap
    simp [M] at div
    simp [S.get] at zero
    rcases wa with rfl|rfl
    all_goals simp [S.get] at h
    all_goals simp only [firstOps,six,List.take_succ_cons,List.take_zero,List.foldl_cons,List.foldl_nil]
    all_goals simp [firstOps,six,applyOp,S.put,S.get,Bank.retrieve,h,M,div,zero]
    all_goals intro i hi;simp [show 8 ≠ i by omega,show 9 ≠ i by omega,show 10 ≠ i by omega]

theorem prepFirst (a : Nat) (wa : a = 23 ∨ a = 24) (s : S) (zero : s.get 10 = 0) (len : Nat) (h : s.get a = len-1) (pos : 0 < len) (cap : len < M) :
    Prepared 6 len s ((firstOps a).foldl applyOp s) := by
  have prod : (len-1)/6*6%M = (len-1)/6*6 := Nat.mod_eq_of_lt (by omega)
  have diff : minus (len-1) ((len-1)/6 * 6) % M = (len-1)%6 := by unfold minus M at *;omega
  simp [S.get] at h
  simp [minus,M] at prod diff
  have first := divFirst a wa s zero (len-1) (by simpa [S.get] using h) (by omega)
  rw [← List.take_append_drop 5 (firstOps a),List.foldl_append]
  generalize ((firstOps a).take 5).foldl applyOp s = u at first ⊢
  obtain ⟨q,w,z,t,m,g⟩ := first
  have l := g a (by omega)
  simp [S.get,h] at q w z l
  rcases wa with rfl|rfl <;> simp at l <;> constructor
  all_goals simp [firstOps,six,applyOp,S.put,S.get,S.ptr,S.base,Bank.retrieve,q,w,z,t,m,l,M,prod,diff,minus,cmp,cond]
  all_goals
    unfold M at cap
    first | omega | (split <;> omega) | (apply Bool.eq_iff_iff.mpr;simp;omega) |
      (intro i hi; simp [show 8 ≠ i by omega,show 9 ≠ i by omega];exact g i hi)

end A64.ISA.Pass
