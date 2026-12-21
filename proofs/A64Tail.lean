import A64Validate
namespace A64.ISA

theorem block_ext (a b : Program) (eq : a.fetch = b.fetch) (n pc : Nat) :
    block a n pc = block b n pc := by
  induction n generalizing pc with
  | zero => rfl
  | succ n ih => simp only [block,instruction,eq,ih]

structure Tail where
  pc : Nat
  body : List Op

def Tail.Valid (img : Image) (r : Tail) :=
  r.pc < M ∧
  block ⟨fetch img, fun _ => none⟩ (r.body.length+1) r.pc =
    some (r.body ++ [.branch img.free false]) ∧
  padded r.body = restoreOps ∧ r.body.all frameOp = true ∧
  fetch img img.free = none ∧ img.free ≠ img.malloc ∧ img.free ≠ img.calloc ∧
  img.free ≠ img.clear

theorem tail_block (img : Image) (e : Env) (r : Tail) (cert : r.Valid img) (s : S)
    (live : s.trap = false) :
    steps (program img e) (r.body.length+1) (withPC s r.pc) =
      some (withPC (pop s) img.free) := by
  have raw := cert.2.1
  rw [block_ext ⟨fetch img, fun _ => none⟩ (program img e) rfl] at raw
  have proof := simulate (program img e) _ (withPC s r.pc) _ live raw
  rw [List.foldl_append,List.length_append] at proof
  have pads := pad_eq r.body s r.pc cert.1 (List.all_eq_true.mp cert.2.2.2.1)
  rw [cert.2.2.1] at pads
  change r.body.foldl applyOp (withPC s r.pc) = _ at pads
  rw [pads] at proof
  exact proof

theorem clobber (e : Env) (x : Bank) (ids : List Nat) (j : Nat)
    (outside : ∀ i ∈ ids, i ≠ j) :
    (ids.foldl (fun b i => b.insert i (e.volatile i % M)) x).get j = x.get j := by
  induction ids generalizing x with
  | nil => rfl
  | cons i ids ih =>
    rw [List.foldl_cons, ih _ (fun k hk => outside k (by simp [hk])),
        Bank.retrieve, if_neg (outside i (by simp))]

theorem final_free (img : Image) (e : Env) (r : Tail) (cert : r.Valid img)
    (s : S) (live : s.trap = false) :
    ∃ t, step (program img e) (withPC s img.free) = some t ∧
      t.pc = s.get 30 ∧ t.sp = s.sp ∧ t.ram = s.ram ∧ t.trap = false ∧
      t.calls = Data.Call.free (s.get 0) :: s.calls ∧
      ∀ j, 19 ≤ j → j ≤ 29 → t.get j = s.get j := by
  obtain ⟨_,_,_,_,missing,m,c,b⟩ := cert
  have no : instruction (program img e) img.free = none := by
    simp [instruction, program, missing]
  unfold step
  simp only [withPC,live,Bool.false_eq_true,if_false,no]
  simp only [program,missing,Option.isSome_none,Bool.false_eq_true,if_false,m,c,b,if_true,Option.some_bind]
  simp only [invoke]
  refine ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro j lo hi
  simp only [S.get,if_neg (show j ≠ 31 by omega)]
  exact clobber e s.x (List.range 18) j (by intro i h; simp at h; omega)

theorem tail_return (img : Image) (e : Env) (r : Tail) (cert : r.Valid img)
    (s : S) (live : s.trap = false) :
    ∃ t, steps (program img e) (r.body.length+1+1) (withPC s r.pc) = some t ∧
      t.pc = (pop s).get 30 ∧ t.sp = (pop s).sp ∧ t.ram = (pop s).ram ∧
      t.trap = false ∧ t.calls = Data.Call.free ((pop s).get 0) :: (pop s).calls ∧
      ∀ j, 19 ≤ j → j ≤ 29 → t.get j = (pop s).get j := by
  rw [steps_add, tail_block img e r cert s live, Option.some_bind]
  simpa only [steps,Option.bind_some] using
    final_free img e r cert (pop s) ((pop_live s).trans live)
end A64.ISA
