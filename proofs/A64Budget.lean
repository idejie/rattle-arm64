import A64Prefix

namespace A64.ISA

/-- Upper envelope for a pass schedule. One unit is one physical instruction
    or one atomic runtime transition. Padding counts towards the image size. -/
def sortBudget (img : Image) (n : Nat) :=
  let scans := max 2048 (min n 65536)
  img.words.size * (1 + n + scans) + 16 + 1

/-- A schedule visits each instruction once outside loops, at most once per
    key in streaming loops and once per bin in scans. This lemma charges a
    caller-provided visit bound, independently of block splitting. -/
theorem schedule_bound (img : Image) (n bins calls : Nat) (visits : List Nat)
    (layout : visits.length ≤ img.words.size)
    (shape : bins = 2048 ∨ bins ≤ n ∧ bins ≤ 65536)
    (counts : ∀ k ∈ visits, k ≤ 1 ∨ k ≤ n ∨ k ≤ bins)
    (external : calls ≤ 16) :
    visits.sum + calls < sortBudget img n := by
  let cap := 1 + n + max 2048 (min n 65536)
  have bound (xs : List Nat) (h : ∀ k ∈ xs, k ≤ 1 ∨ k ≤ n ∨ k ≤ bins) :
      xs.sum ≤ xs.length * cap := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have a := h x (by simp)
      have b := ih (fun y hy => h y (by simp [hy]))
      rw [List.sum_cons,List.length_cons,Nat.succ_mul]
      have : x ≤ cap := by unfold cap; omega
      omega
  have h := Nat.le_trans (bound visits counts) (Nat.mul_le_mul_right cap layout)
  dsimp only [sortBudget]
  unfold cap at h
  omega

theorem block_length (p : Program) (pc fuel : Nat) (ops : List Op)
    (ok : block p fuel pc = some ops) : ops.length ≤ fuel := by
  induction fuel generalizing pc ops with
  | zero => simp [block] at ok; simp [← ok]
  | succ n ih =>
    cases ins : instruction p pc with
    | none => simp [block,ins] at ok
    | some op =>
      cases h : terminal op with
      | true => simp [block,ins,h] at ok; subst ops; simp
      | false =>
        cases r : block p n ((pc+4)%M) with
        | none => simp [block,ins,h,r] at ok
        | some tail =>
          simp [block,ins,h,r] at ok
          subst ops
          exact Nat.succ_le_succ (ih _ _ r)

/-- Every completed block run has a bounded witness in the single-step semantics. -/
theorem run_bound (p : Program) (pc fuel : Nat) (s t : S) (ok : run p pc fuel s = some t) :
    ∃ k, k ≤ 64*(fuel-1) ∧ steps p k s = some t := by
  induction fuel generalizing s with
  | zero => simp [run] at ok
  | succ n ih =>
    rw [run] at ok
    split at ok
    · cases ok; exact ⟨0,Nat.zero_le _,rfl⟩
    · rename_i live
      simp at live
      have pos : ∀ u, run p pc n u = some t → 0 < n := by
        cases n <;> simp [run]
      split at ok
      · rename_i ops cert
        have hn := pos _ ok
        obtain ⟨k,hk,path⟩ := ih _ ok
        have len := block_length _ _ _ _ cert
        exact ⟨ops.length+k,by omega,by rw [steps_add,simulate _ _ _ _ live.1 cert]; exact path⟩
      · split at ok
        · contradiction
        · rename_i u one
          have hn := pos _ ok
          obtain ⟨k,hk,path⟩ := ih _ ok
          exact ⟨k+1,by omega,by rw [steps,one]; exact path⟩

/-- More budget preserves a successful outcome, including a trap. -/
theorem run_mono (p : Program) (pc fuel extra : Nat) (s t : S)
    (ok : run p pc fuel s = some t) : run p pc (fuel+extra) s = some t := by
  induction fuel generalizing s with
  | zero => simp [run] at ok
  | succ n ih =>
    rw [Nat.succ_add,run]
    rw [run] at ok
    split at ok <;> rename_i h <;> simp only [h,if_true,if_false]
    · exact ok
    · split at ok
      · exact ih _ ok
      · split at ok
        · contradiction
        · rename_i u st
          exact ih _ ok

end A64.ISA
