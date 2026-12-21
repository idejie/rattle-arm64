import A64Step
namespace A64.ISA

/-- Stubs are atomic ABI transitions. An unmapped PC has no successor. -/
structure Program where
  fetch : Nat → Option Nat
  stub : Nat → Option (S → Option S) := fun _ => none

def instruction (p : Program) (pc : Nat) : Option Op := do
  guard (pc < M && pc % 4 == 0)
  let w ← p.fetch pc
  decode pc w

def step (p : Program) (s : S) : Option S :=
  if s.trap then none else
  match instruction p s.pc with
  | some op => some (applyOp s op)
  | none => if (p.fetch s.pc).isSome then none else (p.stub s.pc).bind (· s)

def steps (p : Program) : Nat → S → Option S
  | 0, s => some s
  | n+1, s => (step p s).bind (steps p n)

theorem steps_add (p : Program) (n k : Nat) (s : S) :
    steps p (n+k) s = (steps p n s).bind (steps p k) := by
  induction n generalizing s with
  | zero => simp [steps]
  | succ n ih =>
    rw [Nat.succ_add, steps, steps, Option.bind_assoc]
    exact congrArg (Option.bind (step p s)) (funext ih)

def terminal : Op → Bool
  | .brk | .nonzero .. | .bitSet .. | .branch .. | .test .. | .zero .. | .ret .. => true
  | _ => false

/-- A block may end at a control transfer or be cut at any instruction.
    Every instruction must come from the immutable program. -/
def block (p : Program) : Nat → Nat → Option (List Op)
  | 0, _ => some []
  | n+1, pc => do
    let op ← instruction p pc
    if terminal op then return [op]
    return op :: (← block p n ((pc+4)%M))

theorem fallthrough (s : S) (op : Op) (h : terminal op = false) :
    (applyOp s op).pc = (s.pc+4)%M ∧ (applyOp s op).trap = s.trap := by
  cases op <;> simp [terminal] at h <;>
    simp [applyOp, S.ptr, S.put, S.vput, S.write] <;> (repeat' split) <;> simp_all [S.put]

theorem simulate (p : Program) (n : Nat) (s : S) (ops : List Op)
    (live : s.trap = false) (cert : block p n s.pc = some ops) :
    steps p ops.length s = some (ops.foldl applyOp s) := by
  induction n generalizing s ops with
  | zero =>
    simp [block] at cert
    subst ops; rfl
  | succ n ih =>
    cases ins : instruction p s.pc with
    | none => simp [block, ins] at cert
    | some op =>
      have next : step p s = some (applyOp s op) := by simp [step, live, ins]
      cases last : terminal op with
      | true =>
        simp [block, ins, last] at cert
        subst ops
        simp [steps, next]
      | false =>
        obtain ⟨pc, flag⟩ := fallthrough s op last
        cases rest : block p n ((s.pc+4)%M) with
        | none => simp [block, ins, last, rest] at cert
        | some tail =>
          simp [block, ins, last, rest] at cert
          subst ops
          simpa only [List.length_cons, steps, next, Option.bind_some, List.foldl_cons] using
            ih (applyOp s op) tail (flag.trans live) (by rw [pc]; exact rest)

/-- Composition keeps the exact machine state at every cut. -/
inductive Path (p : Program) : S → S → Prop where
  | done (s : S) : Path p s s
  | chunk {s t : S} {n : Nat} {ops : List Op} (live : s.trap = false)
      (cert : block p n s.pc = some ops)
      (rest : Path p (ops.foldl applyOp s) t) : Path p s t
  | external {s u t : S} (call : step p s = some u) (rest : Path p u t) : Path p s t

theorem path_sound (p : Program) (s t : S) (h : Path p s t) :
    ∃ n, steps p n s = some t := by
  induction h with
  | done => exact ⟨0,rfl⟩
  | @chunk s t n ops live cert _ ih =>
    obtain ⟨k,hk⟩ := ih
    exact ⟨ops.length+k, by rw [steps_add, simulate _ _ _ _ live cert]; exact hk⟩
  | external call _ ih =>
    obtain ⟨k,hk⟩ := ih
    exact ⟨k+1, by rw [steps, call]; exact hk⟩

end A64.ISA
