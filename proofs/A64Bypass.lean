import A64Store
namespace A64.ISA.Pass
open A64.Data Radix Count

def Bypass (p : Program) (r : Route) (test : Piece) :=
  r.dispatch.skip = test.pc ∧ test.Valid p (cmpOps r.store.n) [.test r.exit.skip 0] ∧
  test.next = r.exit.addr.pc

def shortCost (r : Route) (test : Piece) :=
  r.dispatch.branch.body.length+1+(test.body.length+1)+r.exit.addr.body.length

theorem skip (p : Program) (r : Route) (v : r.Valid p) (test : Piece) (bp : Bypass p r test)
    (s : S) (pc : s.pc = r.dispatch.branch.pc) (live : s.trap = false) (len : Nat)
    (h : s.get (lenReg r.store.stage) = len-1) (cap : len < M) (pos : 0 < len)
    (short : len < r.store.n) (src : s.get (srcReg r.store.stage) < M) :
    ∃ t, steps p (shortCost r test) s = some t ∧ t.pc = r.tail.pc ∧ t.trap = false ∧
      t.ram = s.ram ∧ (∀ i, 11 ≤ i → t.get i = s.get i) ∧
      t.get 8 = len ∧ t.get 9 = s.get (srcReg r.store.stage) ∧ t.get 10 < M := by
  obtain ⟨_,_,_,_,_,_,⟨width,v,_,_⟩,_,_,ex,_⟩ := v
  obtain ⟨_,_,_,_,_,_,addr,stop⟩ := ex
  obtain ⟨loc,cmp,join⟩ := bp
  have first := Piece.exec v pc live
  have split : dispatch r.store.n r.store.stage =
      divOps r.store.n r.store.stage ++ remOps r.store.n r.store.stage :=
    (List.take_append_drop 6 _).symm
  rw [split,List.foldl_append] at first
  obtain ⟨prod,zero,ok,ram,save⟩ := division _ _ s width _ h (by omega)
  generalize (divOps r.store.n r.store.stage).foldl applyOp s = u at first prod zero ok ram save
  have keep : 11 ≤ lenReg r.store.stage := by unfold lenReg; split <;> decide
  obtain ⟨off,mark,small,flag,z,alive,mem,regs⟩ := remainder _ _ u width len
    ((save _ keep).trans h) pos cap prod
  rw [decide_eq_true short] at flag
  rw [Nat.mod_eq_of_lt short] at off mark
  have idx := z.trans zero
  generalize (remOps r.store.n r.store.stage).foldl applyOp u = a at first off mark small flag alive mem regs idx
  simp only [List.foldl_cons,List.foldl_nil,applyOp,withPC,flag,if_true] at first
  let b := {a with pc := r.dispatch.skip}
  change steps p (r.dispatch.branch.body.length+1) s = some b at first
  have good : b.trap = false := alive.trans (ok.trans live)
  have second := Mask.test_steps cmp (s := b) loc good
  have neq : b.get (if r.store.n = 3 then 10 else 9) ≠ r.store.n := fun e => by have := mark.mp e;omega
  have edge : steps p (test.body.length+1) b =
      some {b with pc := test.next,flags := ISA.cmp (b.get (if r.store.n = 3 then 10 else 9)) r.store.n} := by
    by_cases eq : r.store.n = 3 <;> simp [eq] at neq <;>
      simpa [cmpOps,applyOp,S.put,withPC,cond,ISA.cmp,neq,Piece.next,eq,S.base] using second
  let c := {b with pc := test.next,flags := ISA.cmp (b.get (if r.store.n = 3 then 10 else 9)) r.store.n}
  have same (i : Nat) (hi : 11 ≤ i) : c.get i = s.get i := (regs i hi).trans (save i hi)
  let t := withPC ((address r.store.n r.store.stage).foldl applyOp c) r.exit.addr.endPC
  have third : steps p r.exit.addr.body.length c = some t := Piece.exec addr join good
  have saved (i : Nat) (hi : i ≠ 9) : t.get i = c.get i := by
    simp [t,address,withPC,applyOp,S.get,S.put,Bank.retrieve,Ne.symm hi]
  refine ⟨t,by rw [shortCost,steps_add,steps_add,first,Option.some_bind,edge];exact third,
    stop,good,mem.trans ram,fun i hi => (saved i (by omega)).trans (same i hi),
    (saved 8 (by decide)).trans off,?_,?_⟩
  · have ix : c.get (if r.store.n = 3 then 9 else 10) = 0 := idx
    simp [t,withPC,address,applyOp,same _ (by unfold srcReg;omega : 11 ≤ srcReg r.store.stage),ix,S.put]
    simpa [S.get,Bank.retrieve] using Nat.mod_eq_of_lt src
  · rw [saved 10 (by decide)]
    change a.get 10 < M
    by_cases e : r.store.n = 3
    · exact small e
    · simp [e] at idx;rw [idx];decide
end A64.ISA.Pass
