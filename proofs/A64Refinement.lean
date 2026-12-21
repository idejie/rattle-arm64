import A64Whole

namespace A64.ISA
open A64.Data Radix

theorem schedule_eq (k : Kernel) (ok : k.Valid) (xs : List Nat) :
    plan k xs = ⟨Pass.unionMask xs,dense xs,Pass.numBins xs⟩ := by
  simp [plan,linked_measure_eq _ _ _ ok.1,Pass.unionMask,Pass.numBins,Pass.top,compact_eq,peak_eq,dense]

theorem normal_of_abi (img : Image) (s : S) (e : Env) (k : Kernel)
    (ok : k.Valid) (h : ABI img s e) : Normal k (project s) e.tmp e.hist := by
  refine ⟨h.space,Nat.le_of_lt h.cap,h.aligned,h.size,h.keys,h.stack,?_⟩
  intro large
  rw [schedule_eq _ ok]
  have fresh := h.fresh large
  exact ⟨fresh.1,fresh.2.1⟩

theorem history_eq (k : Kernel) (ok : k.Valid) (s : S) (e : Env) (r : Exit)
    (ret : executeSort k (project s) e.tmp e.hist e.volatile = .returned r) :
    history e (input (project s)) = r.calls := by
  unfold executeSort at ret
  unfold history
  rw [input_length]
  split at ret
  next short => cases ret;rw [if_pos (show s.get 1 < 2 from short)]
  next long =>
    dsimp only at ret
    split at ret
    · contradiction
    split at ret
    · contradiction
    cases ret
    rw [if_neg (show ¬s.get 1 < 2 from long)]
    simp only [schedule_eq _ ok,cleanup,Plan.steps,Pass.resets,project]
    split <;> rfl

/-- Model and machine agree at the caller without a fuel or execution oracle. -/
theorem refinement (img : Image) (e : Env) (b : Body) (v : b.Valid img e)
    (k : Kernel) (ok : k.Valid) (s : S) (h : ABI img s e) (scratch : Nat → Buffer) :
    ∃ t r, steps (program img e) (b.cost (input (project s))) s = some t ∧
      executeSort k (project s) e.tmp e.hist e.volatile = .returned r ∧
      t.trap = false ∧ t.pc = r.pc ∧ t.sp = r.cpu.sp ∧
      (∀ j, 19 ≤ j → j ≤ 29 → t.get j = r.cpu.reg j) ∧
      t.calls = r.calls.reverse ++ s.calls ∧
      protocol (layout (project s) e.tmp e.hist (plan k (input (project s)))) .empty r.calls = true ∧
      array t.read (s.get 0) (s.get 1) = array r.cpu.mem (s.get 0) (s.get 1) ∧
      array t.read (s.get 0) (s.get 1) = runtimeSort (input (project s)) scratch := by
  obtain ⟨t,path,live,back,sp,regs,calls,result⟩ := machine _ _ _ v s h scratch
  obtain ⟨r,ret,keep,pc,arr⟩ := returns k ok _ _ _ e.volatile scratch (normal_of_abi _ _ _ _ ok h)
  rw [history_eq _ ok _ _ r ret] at calls
  exact ⟨t,r,path,ret,live,back.trans pc.symm,sp.trans keep.1.symm,
    fun i l u => (regs i l u).trans (keep.2 i l (by omega)).symm,calls,
    releases _ _ _ _ _ _ ret,result.trans arr.symm,result⟩
end A64.ISA
