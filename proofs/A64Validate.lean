import A64Return
namespace A64.ISA
open A64.Data

/-- Uniqueness makes an independent sorting algorithm an efficient reference
    for the same postcondition, even for a large sparse histogram. -/
theorem unique (xs ys : List Nat) (p : xs.Perm ys) (sx : Radix.Ordered id xs)
    (sy : Radix.Ordered id ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact (List.eq_nil_of_length_eq_zero p.length_eq.symm).symm
  | cons x xs ih =>
    cases ys with
    | nil => have := p.length_eq; simp at this
    | cons y ys =>
      obtain ⟨a,b⟩ := List.pairwise_cons.mp sx
      obtain ⟨c,d⟩ := List.pairwise_cons.mp sy
      have xy : x ≤ y := by
        rcases List.mem_cons.mp (p.mem_iff.mpr (List.mem_cons_self ..)) with h|h
        · exact Nat.le_of_eq h.symm
        · exact a y h
      have yx : y ≤ x := by
        rcases List.mem_cons.mp (p.mem_iff.mp (List.mem_cons_self ..)) with h|h
        · exact Nat.le_of_eq h.symm
        · exact c x h
      have := Nat.le_antisymm xy yx
      subst y
      exact congrArg (List.cons x) (ih ys p.cons_inv b d)

def reference (xs : List Nat) := xs.mergeSort (fun a b => decide (a ≤ b))

theorem reference_eq (xs : List Nat) (scratch : Nat → Radix.Buffer) (valid : ∀ x ∈ xs, x < M) :
    reference xs = Radix.runtimeSort xs scratch := by
  obtain ⟨perm,sorted⟩ := Radix.runtime_correct xs scratch valid
  apply unique _ _ ((List.mergeSort_perm _ _).trans perm.symm) _ sorted
  have ok := List.sorted_mergeSort (le := fun a b : Nat => decide (a ≤ b))
    (by simp; intros; omega) (by simp; intros; omega) xs
  simpa [reference,Radix.Ordered] using ok

def compareRun (img : Image) (e : Env) (fuel : Nat) (s : S) : Bool :=
  match toCaller (program img e) fuel s with
  | none => false
  | some t =>
    !t.trap && t.pc == s.get 30 && t.sp == s.sp &&
    (List.range' 19 11).all (fun j => t.get j == s.get j) &&
    array t.read (s.get 0) (s.get 1) == reference (input (project s))

theorem forward_checked (img : Image) (k : Kernel) (e : Env) (s : S) (fuel : Nat)
    (valid : k.Valid) (pre : Normal k (project s) e.tmp e.hist)
    (ok : compareRun img e fuel s = true) (scratch : Nat → Radix.Buffer) :
    ∃ n t r, steps (program img e) n s = some t ∧
      executeSort k (project s) e.tmp e.hist e.volatile = .returned r ∧
      t.trap = false ∧ t.pc = r.pc ∧ t.sp = r.cpu.sp ∧
      (∀ j, 19 ≤ j → j ≤ 29 → t.get j = r.cpu.reg j) ∧
      array t.read (s.get 0) (s.get 1) = array r.cpu.mem (s.get 0) (s.get 1) ∧
      array t.read (s.get 0) (s.get 1) = Radix.runtimeSort (input (project s)) scratch := by
  obtain ⟨r,ret,keep,pc,sorted⟩ := returns k valid _ _ _ e.volatile scratch pre
  unfold compareRun at ok
  split at ok
  · contradiction
  · rename_i t hr
    obtain ⟨n,hn⟩ := path_sound _ _ _ (caller_path _ _ _ _ hr)
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.all_eq_true] at ok
    obtain ⟨⟨⟨⟨trap,link⟩,sp⟩,regs⟩,arr⟩ := ok
    have result := arr.trans (reference_eq _ scratch pre.2.2.2.2.1)
    refine ⟨n,t,r,hn,ret,trap,link.trans pc.symm,sp.trans keep.1.symm,?_,
      result.trans sorted.symm,result⟩
    intro j lo hi
    exact (regs j (by rw [List.mem_range']; exact ⟨j-19,by omega,by omega⟩)).trans
      (keep.2 j lo (by omega)).symm
end A64.ISA
