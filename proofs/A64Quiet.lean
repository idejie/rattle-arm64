import A64Pass
namespace A64.ISA

/-- Restrict fetch to instructions that leave SP alone. There are no runtime
    stubs in this view. Successful traces lift back to the original image. -/
def quietOp : Op → Bool
  | .addImm d .. | .sub d _ _ true false => d != 31
  | .pair _ _ a _ mode .. => mode == 2 || a != 31
  | .mem _ a _ _ _ post _ => !post || a != 31
  | _ => true

def quiet (p : Program) : Program :=
  ⟨fun pc => if (instruction p pc).any quietOp then p.fetch pc else none, fun _ => none⟩

theorem quiet_op (op : Op) (s : S) (ok : quietOp op = true) :
    (applyOp s op).sp = s.sp ∧ (applyOp s op).calls = s.calls := by
  cases op <;> simp [quietOp] at ok <;>
    simp [applyOp,S.put,S.ptr,S.write,S.vput] <;> (repeat' split) <;> simp_all [S.put]

theorem quiet_step {p : Program} {s t : S} (h : step (quiet p) s = some t) :
    step p s = some t ∧ t.sp = s.sp ∧ t.calls = s.calls := by
  have eq : instruction (quiet p) s.pc =
      if (instruction p s.pc).any quietOp then instruction p s.pc else none := by
    by_cases c : (instruction p s.pc).any quietOp = true
    · rw [if_pos c];unfold instruction; simp only [quiet, c, if_true]
    rw [if_neg c];unfold instruction
    simp only [quiet,c,if_false,bind,Option.bind]
    split <;> rfl
  unfold step at *
  rw [eq] at h
  cases ins : instruction p s.pc with
  | none => simp [ins,quiet] at h
  | some op =>
    cases live : s.trap <;> cases k : quietOp op <;> simp [live,ins,k,quiet] at h
    subst t
    exact ⟨rfl,quiet_op op s k⟩

theorem quiet_steps {p : Program} {s t : S} {n : Nat} (h : steps (quiet p) n s = some t) :
    steps p n s = some t ∧ t.sp = s.sp ∧ t.calls = s.calls := by
  induction n generalizing s with
  | zero => simp [steps] at h;subst t; exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    rw [steps] at h
    cases a : step (quiet p) s with
    | none => simp [a] at h
    | some u =>
      rw [a,Option.some_bind] at h
      obtain ⟨path,sp,c⟩ := quiet_step a
      obtain ⟨tail,sp',c'⟩ := ih h
      exact ⟨by rw [steps,path];exact tail,sp'.trans sp,c'.trans c⟩

theorem quiet_block {p : Program} {pc n : Nat} {ops : List Op}
    (raw : block p n pc = some ops) (valid : ops.all quietOp = true) :
    block (quiet p) n pc = some ops := by
  induction n generalizing pc ops with
  | zero => exact raw
  | succ n ih =>
    cases ins : instruction p pc with
    | none => simp [block,ins] at raw
    | some op =>
      have eq (h : quietOp op = true) : instruction (quiet p) pc = some op := by
        rw [← ins];unfold instruction;simp only [quiet,ins,Option.any,h,if_true]
      by_cases a : terminal op = true
      · simp [block,ins,a] at raw
        subst ops
        simp at valid
        simp [block,eq valid,a]
      cases b : block p n ((pc+4)%M) with
      | none => simp [block,ins,a,b] at raw
      | some xs =>
        simp [block,ins,a,b] at raw
        subst ops
        simp only [List.all_cons,Bool.and_eq_true] at valid
        simp [block,eq valid.1,a,ih b valid.2]

namespace Pass
def Route.Silent (r : Route) :=
  [r.count.ops,r.rest.ops,r.split.test.body,r.split.addr.body,r.link.start.body,
   r.link.scan.body,r.dispatch.branch.body,r.dispatch.setup.body,r.store.ops,r.tail.ops,
   r.exit.test.body,r.exit.addr.body,r.short.body].all (fun xs => xs.all quietOp) = true

set_option maxHeartbeats 1000000 in
theorem silent_valid {p : Program} {r : Route} (v : r.Valid p) (ok : r.Silent) :
    r.Valid (quiet p) := by
  simp only [Route.Silent,List.all_cons,List.all_nil,Bool.and_eq_true,and_true] at ok
  rcases ok with ⟨a,b,c,d,e,f,g,h,i,j,k,l,m⟩
  unfold Route.Valid Count.Route.Valid Split.Valid Link.Valid ScanRoute.Valid
    Dispatch.Valid Scatter.Valid Piece.Valid at v ⊢
  simp only [and_assoc] at v ⊢
  -- Unchanged fields pass through verbatim. Each fetch equality is
  -- transported using the matching list of permitted instructions.
  repeat' first
    | assumption
    | (obtain ⟨item,v⟩ := v
       apply And.intro
       · first
         | exact item
         | apply quiet_block item
           simp only [List.all_append,List.all_cons,List.all_nil,quietOp,Bool.and_true]
           assumption)
end Pass
end A64.ISA
