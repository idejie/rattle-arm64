import A64Route
namespace A64.ISA.Pass
open A64.Data Radix Count

theorem setup (r : Count.Route) (s : S) (len : Nat)
    (width : r.n = 3 ∨ r.n = 5) (n : s.get 22 = len) (cap : len < M)
    (off : s.get 8 = len%r.n) (test : s.get (if r.n = 3 then 10 else 9) = r.n ↔ len%r.n = 0)
    (small : r.n = 3 → s.get 10 < M) :
    let t := (enter r.n r.stage).foldl applyOp s
    Ready r t (s.get (srcReg r.stage)) (len-len%r.n) (len%r.n) ∧ Same s t ∧ t.trap = s.trap := by
  have src : srcReg r.stage ≠ 31 := by unfold srcReg;omega
  have a : 9 ≠ srcReg r.stage := by unfold srcReg;omega
  have b : 10 ≠ srcReg r.stage := by unfold srcReg;omega
  have c : 11 ≠ srcReg r.stage := by unfold srcReg;omega
  have d : 12 ≠ srcReg r.stage := by unfold srcReg;omega
  rcases width with w|w
  all_goals
    simp [w,S.get] at off test small n
    simp [Ready,Same,enter,w,bias,applyOp,S.base,S.get,S.ptr,S.put,Bank.retrieve,src,a,b,c,d,n,
      off,small,test]
    repeat' apply And.intro
    all_goals first | (unfold minus M at *;omega) |
      (intro i hi; simp [show 9 ≠ i by omega,show 10 ≠ i by omega,show 11 ≠ i by omega,
        show 12 ≠ i by omega])

theorem run_dispatch (p : Program) (r : Count.Route) (d : Dispatch) (v : d.Valid p r)
    (s : S) (pc : s.pc = d.branch.pc) (live : s.trap = false) (len : Nat)
    (n : s.get 22 = len) (h : s.get (lenReg r.stage) = len-1) (cap : len < M)
    (large : r.n ≤ len) :
    ∃ t, steps p (d.branch.body.length+1+d.setup.body.length) s = some t ∧
      t.pc = r.pc ∧ t.trap = false ∧ Same s t ∧
      Ready r t (s.get (srcReg r.stage)) (len-len%r.n) (len%r.n) := by
  obtain ⟨width,v,eq,w,last⟩ := v
  have first := Piece.exec v pc live
  have split : dispatch r.n r.stage = divOps r.n r.stage ++ remOps r.n r.stage :=
    (List.take_append_drop 6 _).symm
  rw [split,List.foldl_append] at first
  obtain ⟨prod,_,ok,ram,save⟩ := division _ _ s width _ h (by omega)
  generalize (divOps r.n r.stage).foldl applyOp s = u at first prod ok ram save
  have keep : 11 ≤ lenReg r.stage := by unfold lenReg; split <;> decide
  obtain ⟨off,test,small,flag,_,alive,mem,regs⟩ := remainder _ _ u width len
    ((save _ keep).trans h) (by omega) cap prod
  rw [decide_eq_false (by omega)] at flag
  generalize (remOps r.n r.stage).foldl applyOp u = a at first off test small flag alive mem regs
  simp only [List.foldl_cons,List.foldl_nil,applyOp,withPC,flag,Bool.false_eq_true,if_false] at first
  let b := {a with pc := d.branch.next}
  change steps p (d.branch.body.length+1) s = some b at first
  have same (i : Nat) (hi : 11 ≤ i) : b.get i = s.get i := (regs i hi).trans (save i hi)
  have good : b.trap = false := alive.trans (ok.trans live)
  have path : steps p d.setup.body.length b =
      some (withPC ((enter r.n r.stage).foldl applyOp b) d.setup.endPC) := Piece.exec w eq good
  obtain ⟨ready,f,tr⟩ := setup r b len width ((same 22 (by decide)).trans n) cap off test small
  rw [same (srcReg _) (by unfold srcReg;omega)] at ready
  refine ⟨withPC ((enter r.n r.stage).foldl applyOp b) d.setup.endPC,?_,?_,tr.trans good,⟨f.1.trans (mem.trans ram),fun i hi =>
    (f.2 i hi).trans (same i (by omega))⟩,ready⟩
  · rw [steps_add,first];exact path
  · exact last

theorem exit_state (r : Count.Route) (s u : S) (src done rem : Nat)
    (ne : r.n ≠ 1) (ready : Ready r s src done rem) (base : s.get (srcReg r.stage) = src)
    (carry : Carry r.n s u) (three : r.n = 3 → u.get 9 = u.get 11)
    (other : r.n ≠ 3 → u.get 10 = u.get 12) : AtSplit r u src done rem := by
  obtain ⟨off,mark,a,b⟩ := ready
  rw [AtSplit,carry (srcReg _) (Or.inl (by unfold srcReg;omega)),base]
  have save := (carry 8 (Or.inr ⟨ne,Or.inl rfl⟩)).trans off
  by_cases eq : r.n = 3
  · obtain ⟨_,stop,_,small⟩ := a eq
    have h := carry 10 (by unfold Saved;omega)
    simp [eq] at mark
    simp [eq,save,h,small,mark,three eq,carry 11 (by unfold Saved;omega),stop]
  · obtain ⟨_,stop,_⟩ := b eq
    simp [eq] at mark
    have neg := (other eq).trans ((carry 12 (by unfold Saved;omega)).trans stop)
    simp [eq,save,neg,carry 9 (by unfold Saved;omega),mark]
    exact Nat.mod_lt _ (by decide)
end A64.ISA.Pass
