import A64Short
namespace A64.ISA
set_option maxHeartbeats 350000

structure Route where
  entry : Nat
  first : List Op
  target : Nat
  last : List Op

def Route.resume (r : Route) := (bump r.entry r.first.length + 4)%M

def Route.Valid (r : Route) (p : Program) :=
  r.entry < M ∧
  block p (r.first.length+1) r.entry = some (r.first ++ [.test r.target 2]) ∧
  block p (r.last.length+1) r.resume = some (r.last ++ [.ret 30]) ∧
  padded r.first = saveOps ∧ padded r.last = restoreOps ∧
  r.first.all frameOp = true ∧ r.last.all frameOp = true

def withPC (s : S) (pc : Nat) : S := {s with pc}

theorem entry_sim (p : Program) (r : Route) (cert : r.Valid p) (s : S)
    (start : s.pc = r.entry) (live : s.trap = false) :
    steps p (r.first.length+1) s =
      some (withPC (gate s) (if 2 ≤ s.get 1 then r.target else r.resume)) := by
  have proof := simulate p _ s _ live (start.symm ▸ cert.2.1 :
    block p (r.first.length+1) s.pc = some (r.first ++ [.test r.target 2]))
  rw [List.foldl_append, List.length_append] at proof
  have pads := pad_eq r.first s s.pc (by rw [start]; exact cert.1)
    (List.all_eq_true.mp cert.2.2.2.2.2.1)
  rw [cert.2.2.2.1, start] at pads
  change r.first.foldl applyOp {s with pc := r.entry} = _ at pads
  rw [← start] at pads
  change r.first.foldl applyOp s = withPC (gate s) _ at pads
  rw [pads] at proof
  simp only [List.length_cons, List.length_nil, List.foldl_cons, List.foldl_nil] at proof
  rw [proof]
  simp [applyOp, cond, withPC, gate_cond, start, Route.resume]
  split <;> rfl

theorem exit_sim (p : Program) (r : Route) (cert : r.Valid p) (s : S)
    (live : s.trap = false) :
    steps p (r.last.length+1) (withPC s r.resume) =
      some (withPC (pop s) ((pop s).get 30)) := by
  have proof := simulate p _ (withPC s r.resume) _ live cert.2.2.1
  rw [List.foldl_append, List.length_append] at proof
  have pads := pad_eq r.last s r.resume (Nat.mod_lt _ (by decide))
    (List.all_eq_true.mp cert.2.2.2.2.2.2)
  rw [cert.2.2.2.2.1] at pads
  change r.last.foldl applyOp (withPC s r.resume) = _ at pads
  rw [pads] at proof
  exact proof

theorem stack_only (s : S) (base : Nat) (sp : s.sp = base+80) (small : s.sp < M)
    (a : Nat) (ha : a < M) (ext : a < base ∨ s.sp ≤ a) :
    (pop (gate s)).read a = s.read a := by
  have off : (s.sp + (M-80)) % M = base := by
    rw [show s.sp + (M-80) = base + M by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  have add (i : Nat) (hi : i ≤ 80) : (base+i)%M = base+i := Nat.mod_eq_of_lt (by omega)
  have z : base%M = base := Nat.mod_eq_of_lt (by omega)
  have ram (u : S) : (pop u).ram = u.ram := by rfl
  unfold S.read
  rw [ram, gate_mem,off]
  simp only [spill,z,Nat.mod_eq_of_lt ha, Nat.add_assoc,Nat.reduceAdd,Bank.retrieve,
    add 8 (by decide),add 16 (by decide),add 24 (by decide),add 32 (by decide),
    add 40 (by decide),add 48 (by decide),add 56 (by decide),add 64 (by decide),
    add 72 (by decide)]
  repeat' split
  all_goals first | rfl | omega

theorem finish_short (p : Program) (r : Route) (s : S) (short : s.get 1 < 2)
    (safe : s.get 0 + s.get 1*8 ≤ M)
    (sep : Data.apart (s.sp-80) 10 (s.get 0) (s.get 1)) (scratch : Nat → Radix.Buffer) :
    ∀ a u : S,
    steps p (r.first.length+1) s = some (withPC a r.resume) →
    steps p (r.last.length+1) (withPC a r.resume) = some (withPC u (u.get 30)) →
    u.trap = false → u.calls = s.calls →
    (u.sp = s.sp ∧ ∀ i, u.get i = s.get i) →
    (∀ i, i < M → (i < s.sp-80 ∨ s.sp ≤ i) → u.read i = s.read i) →
    ∃ t, steps p ((r.first.length+1)+(r.last.length+1)) s = some t ∧
      t.trap = false ∧ t.pc = s.get 30 ∧ t.sp = s.sp ∧
      (∀ j, t.get j = s.get j) ∧ t.calls = s.calls ∧
      Data.array t.read (s.get 0) (s.get 1) = Radix.runtimeSort (Data.input (project s)) scratch := by
  intro a u first last hflag hcalls state outside
  obtain ⟨stack,regs⟩ := state
  rw [steps_add,first,Option.some_bind,last]
  refine ⟨withPC u (u.get 30),rfl,hflag,regs 30,stack,regs,hcalls,?_⟩
  rw [Radix.runtimeSort, if_pos (by simpa [Data.input,project,Data.array] using short)]
  apply List.ext_getElem (by simp [Data.input,project,Data.array])
  intro i hi _
  simp [Data.array] at hi
  simp only [Data.input,project,Data.array,List.getElem_ofFn]
  unfold Data.apart at sep
  exact outside (s.get 0 + i*8) (by omega) (by omega)

theorem pop_live (a : S) : (pop a).trap = a.trap := by rfl
theorem pop_calls (a : S) : (pop a).calls = a.calls := by rfl
theorem gate_calls (s : S) : (gate s).calls = s.calls := by rfl

theorem short_return (p : Program) (r : Route) (cert : r.Valid p) (s : S)
    (start : s.pc = r.entry) (live : s.trap = false) (short : s.get 1 < 2)
    (space : 80 ≤ s.sp) (small : s.sp < M) (bounded : ∀ i, s.get i < M)
    (safe : s.get 0 + s.get 1*8 ≤ M)
    (sep : Data.apart (s.sp-80) 10 (s.get 0) (s.get 1)) (scratch : Nat → Radix.Buffer) :
    ∃ t, steps p ((r.first.length+1)+(r.last.length+1)) s = some t ∧
      t.trap = false ∧ t.pc = s.get 30 ∧ t.sp = s.sp ∧
      (∀ j, t.get j = s.get j) ∧ t.calls = s.calls ∧
      Data.array t.read (s.get 0) (s.get 1) = Radix.runtimeSort (Data.input (project s)) scratch := by
  have sp : s.sp = s.sp-80+80 := by omega
  have first := entry_sim p r cert s start live
  rw [if_neg (by omega)] at first
  have active := (gate_live s).trans live
  exact finish_short p r s short safe sep scratch (gate s) (pop (gate s)) first
    (exit_sim p r cert _ active) ((pop_live _).trans active)
    ((pop_calls _).trans (gate_calls s))
    (stack_roundtrip s _ sp small bounded) (stack_only s _ sp small)
end A64.ISA
