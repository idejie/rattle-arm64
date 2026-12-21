import A64Head
namespace A64.ISA.Pass
open A64.Data Radix Count

def Head.cost (d : Head) (r : Route) (len : Nat) :=
  d.branch.body.length+1+
    if len < r.count.n then d.skip.body.length+1+r.split.addr.body.length else d.setup.body.length

structure Launch (r : Route) (s t : S) (len : Nat) : Prop where
  sp : t.sp = s.sp
  calls : t.calls = s.calls
  ram : t.ram = s.ram
  keep : High s t
  live : t.trap = false
  tiny : len/r.count.n = 0 → t.pc = r.rest.pc ∧ t.get 8 = len ∧
    t.get 9 = s.get (srcReg r.count.stage) ∧ Bounded r.rest t
  big : len/r.count.n ≠ 0 → t.pc = r.count.pc ∧
    Ready r.count t (s.get (srcReg r.count.stage)) (r.count.n*(len/r.count.n))
      (len-r.count.n*(len/r.count.n)) ∧ (∀ i, 13 ≤ i → i ≤ 17 → t.get i < M)

theorem launch_prepared (p : Program) (r : Route) (valid : r.Valid p) (d : Head) (ops : List Op) (v : d.Body p r ops)
    (s : S) (pc : s.pc = d.branch.pc) (live : s.trap = false) (len : Nat)
    (steady : (ops.foldl applyOp s).sp = s.sp ∧ (ops.foldl applyOp s).calls = s.calls)
    (head : Prepared r.count.n len s (ops.foldl applyOp s)) (n : s.get 22 = len)
    (cap : len < M) (pos : 0 < len) (src : s.get (srcReg r.count.stage) < M)
    (scratchOk : ∀ i, 11 ≤ i → i ≤ 17 → s.get i < M) :
    ∃ t, steps p (d.cost r len) s = some t ∧ Launch r s t len := by
  obtain ⟨size,code,enter,setup,stop,cmp,join⟩ := v
  have width : r.count.n = 5 ∨ r.count.n = 6 := by omega
  have first := Piece.exec code pc live
  generalize ops.foldl applyOp s = a at first head steady
  obtain ⟨off,mark,zero,flag,alive,mem,keep⟩ := head
  have same := keep (srcReg _) (by unfold srcReg;omega : 11 ≤ srcReg r.count.stage)
  by_cases short : len < r.count.n
  · rw [decide_eq_true short] at flag
    rw [Nat.mod_eq_of_lt short] at off mark
    simp only [List.foldl_cons,List.foldl_nil,applyOp,withPC,flag,if_true] at first
    let b := {a with pc := d.skip.pc}
    change steps p (d.branch.body.length+1) s = some b at first
    have good : b.trap = false := alive.trans live
    have neq : b.get 9 ≠ r.count.n := fun e => by have := mark.mp e;omega
    have edge := Mask.test_steps cmp (s := b) rfl good
    let c := {b with pc := d.skip.next,flags := ISA.cmp (b.get 9) r.count.n}
    have next : steps p (d.skip.body.length+1) b = some c := by
      simpa [c,cmpOps,applyOp,S.put,withPC,cond,ISA.cmp,neq,Piece.next,S.base,
        show r.count.n ≠ 3 by omega] using edge
    let t := withPC ((address r.count.n r.count.stage).foldl applyOp c) r.split.addr.endPC
    obtain ⟨_,_,tn,_,_,_,addr,last⟩ := valid.2.2.1
    have path : steps p r.split.addr.body.length c = some t := Piece.exec addr join good
    have saved (i : Nat) (hi : i ≠ 9) : t.get i = a.get i := by
      simp [t,address,withPC,applyOp,S.get,S.put,Bank.retrieve,Ne.symm hi,c,b]
    refine ⟨t,?_,steady.1,steady.2,mem,fun i hi => (saved i (by omega)).trans (keep i (by omega)),good,
      fun _ => ⟨last,(saved 8 (by decide)).trans off,?_,?_⟩,
      fun he => False.elim (he (Nat.div_eq_of_lt short))⟩
    · rw [Head.cost,if_pos short,steps_add,first,Option.some_bind,steps_add,next];exact path
    · have ix : c.get 10 = 0 := zero
      have base : c.get (srcReg r.count.stage) = s.get (srcReg r.count.stage) := same
      simp [t,address,withPC,applyOp,S.put,show r.count.n ≠ 3 by omega,ix,base]
      simpa [S.get,Bank.retrieve] using Nat.mod_eq_of_lt src
    · intro i hi
      simp [scratch,tn] at hi
      rw [saved i (by omega)]
      by_cases ten : i = 10
      · rw [ten,zero];decide
      rw [keep i (by omega)];exact scratchOk i (by omega) hi.2
  · rw [decide_eq_false short] at flag
    simp only [List.foldl_cons,List.foldl_nil,applyOp,withPC,flag,Bool.false_eq_true,if_false] at first
    let b := {a with pc := d.branch.next}
    change steps p (d.branch.body.length+1) s = some b at first
    have good : b.trap = false := alive.trans live
    let t := withPC ((startOps r.count.n r.count.stage).foldl applyOp b) d.setup.endPC
    have path : steps p d.setup.body.length b = some t := Piece.exec setup enter good
    obtain ⟨ready,f,tr⟩ := begin_batch _ b len width ((keep 22 (by decide)).trans n) cap off mark
    have base : b.get (srcReg r.count.stage) = s.get (srcReg r.count.stage) := same
    have a1 : len-len%r.count.n = r.count.n*(len/r.count.n) := by
      rcases width with e|e <;> rw [e] <;> omega
    have a2 : len%r.count.n = len-r.count.n*(len/r.count.n) := by rcases width with e|e <;> rw [e] <;> omega
    rw [base,a1,a2] at ready
    have saved (i : Nat) (hi : 13 ≤ i) : t.get i = s.get i :=
      (f.2 i hi).trans (keep i (by omega))
    exact ⟨t,by rw [Head.cost,if_neg short,steps_add,first];exact path,
      steady.1,steady.2,f.1.trans mem,fun i hi => saved i (by omega),tr.trans good,
      fun he => False.elim (by rcases width with e|e <;> rw [e] at he short <;> omega),
      fun _ => ⟨stop,ready,fun i hi hj => by rw [saved i hi];exact scratchOk i (by omega) hj⟩⟩
theorem launch (p : Program) (r : Route) (valid : r.Valid p) (d : Head) (v : d.Valid p r)
    (s : S) (pc : s.pc = d.branch.pc) (live : s.trap = false) (len : Nat)
    (h : s.get (lenReg r.count.stage) = len-1) (n : s.get 22 = len)
    (cap : len < M) (pos : 0 < len) (src : s.get (srcReg r.count.stage) < M)
    (scratchOk : ∀ i, 11 ≤ i → i ≤ 17 → s.get i < M) :
    ∃ t, steps p (d.cost r len) s = some t ∧ Launch r s t len := by
  refine launch_prepared p r valid d _ v s pc live len ?_ (prep _ s _ h pos cap v.1) n cap pos src scratchOk
  unfold countOps;split <;> simp [six,dispatch,applyOp,S.put,S.ptr]
end A64.ISA.Pass
