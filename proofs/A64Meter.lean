import A64Count

namespace A64.ISA

/-- Failure states distinguish an exhausted budget from a bad fetch or
    runtime contract. Traps are observable machine states. -/
inductive Stop where
  | exhausted (pc : Nat)
  | invalid (pc : Nat)
  | runtime (pc : Nat)
  | done (s : S)

def Stop.state : Stop → Option S
  | .done s => some s
  | _ => none

def inspect (p : Program) (pc : Nat) : Nat → S → Stop
  | 0, s => .exhausted s.pc
  | n+1, s =>
    if s.trap || s.pc == pc then .done s
    else match block p 64 s.pc with
    | some ops => inspect p pc n (ops.foldl applyOp s)
    | none => match step p s with
      | some u => inspect p pc n u
      | none => if (p.stub s.pc).isSome && (p.fetch s.pc).isNone then .runtime s.pc
                else .invalid s.pc

theorem inspect_eq (p : Program) (pc fuel : Nat) (s : S) :
    (inspect p pc fuel s).state = run p pc fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [inspect,run]
    split
    · rfl
    cases b : block p 64 s.pc with
    | some ops => exact ih _
    | none =>
      cases q : step p s with
      | some u => exact ih _
      | none => simp only []; split <;> rfl

/-- Fuel-independent trace. A chunk charges its actual instruction count.
    Fallback steps include calls and partial blocks ending at a failed fetch. -/
inductive Execution (p : Program) (pc : Nat) : S → S → Nat → Prop where
  | done (s : S) (stop : (s.trap || s.pc == pc) = true) : Execution p pc s s 0
  | chunk {s t : S} {ops : List Op} {cost : Nat}
      (live : (s.trap || s.pc == pc) = false)
      (cert : block p 64 s.pc = some ops)
      (rest : Execution p pc (ops.foldl applyOp s) t cost) :
      Execution p pc s t (ops.length + cost)
  | single {s u t : S} {cost : Nat}
      (live : (s.trap || s.pc == pc) = false)
      (miss : block p 64 s.pc = none) (st : step p s = some u)
      (rest : Execution p pc u t cost) : Execution p pc s t (cost+1)

theorem nonempty_block (p : Program) (pc n : Nat) (ops : List Op)
    (cert : block p (n+1) pc = some ops) : 0 < ops.length := by
  cases ins : instruction p pc with
  | none => simp [block,ins] at cert
  | some op =>
    cases e : terminal op <;> cases r : block p n ((pc+4)%M) <;>
      simp [block,ins,e,r] at cert <;> subst ops <;> simp

theorem Execution.enough {p : Program} {pc cost : Nat} {s t : S}
    (trace : Execution p pc s t cost) (fuel : Nat) (fits : cost < fuel) :
    steps p cost s = some t ∧ run p pc fuel s = some t := by
  induction trace generalizing fuel with
  | done s stop =>
    cases fuel
    · omega
    · simp [steps,run,stop]
  | @chunk s t ops cost live cert _ ih =>
    have hl : s.trap = false := (Bool.or_eq_false_iff.mp live).1
    have := nonempty_block p _ 63 _ cert
    cases fuel with
    | zero => omega
    | succ n =>
      obtain ⟨a,b⟩ := ih n (by omega)
      rw [steps_add,simulate p _ s _ hl cert,Option.some_bind]
      exact ⟨a,by simpa [run,live,cert] using b⟩
  | single live miss st _ ih =>
    cases fuel with
    | zero => omega
    | succ n =>
      obtain ⟨a,b⟩ := ih n (by omega)
      exact ⟨by rw [steps,st];exact a,by simpa [run,live,miss,st] using b⟩

theorem scheduled_execution (img : Image) (e : Env) (s t : S) (bins calls : Nat)
    (visits : List Nat) (layout : visits.length ≤ img.words.size)
    (shape : bins = 2048 ∨ bins ≤ s.get 1 ∧ bins ≤ 65536)
    (counts : ∀ k ∈ visits, k ≤ 1 ∨ k ≤ s.get 1 ∨ k ≤ bins)
    (external : calls ≤ 16)
    (trace : Execution (program img e) (s.get 30) s t (visits.sum + calls)) :
    steps (program img e) (visits.sum + calls) s = some t ∧
    run (program img e) (s.get 30) (sortBudget img (s.get 1)) s = some t :=
  trace.enough _ (schedule_bound _ _ _ _ _ layout shape counts external)

end A64.ISA
