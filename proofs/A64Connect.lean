import A64Start
namespace A64.ISA.Pass
open A64.Data Radix Count

variable {l : Count.Layout}

theorem first_fit (xs : List Nat) (x : Nat) (small : x < M) :
    digit (if dense xs then 6 else 0) (active xs) x < numBins xs := by
  cases h : dense xs
  · simp [digit,numBins,h];omega
  · have a := Count.mask_eq x (unionMask xs) small true
    simp only [if_true] at a
    simp only [h,if_true,active,numBins,digit,← a,top,peak_eq]
    exact Nat.lt_succ_of_le (Nat.le_trans Nat.and_le_right (Nat.le_max_left _ _))

theorem start (img : Image) (e : Env) (i : Init) (r : Route) (cert : r.Valid (program img e))
    (z : Scatter.Target l) (xs : List Nat) (s u : S) (pre : InputState z e xs s)
    (v : i.Valid (program img e) r (dense xs) img.calloc)
    (pc : u.pc = i.head.branch.pc) (fix : Fixed z xs u) :
    ∃ t, steps (program img e) (i.head.cost r l.len) u = some t ∧
      Control u t u.calls ∧ Entry r z (active xs) xs t (l.len/r.count.n) := by
  obtain ⟨_,_,_,_,head,width,stage,store,mode,masks⟩ := v
  let a := if dense xs then 24 else 23
  have cap := l.bound
  have prep : Prepared r.count.n l.len u ((firstOps a).foldl applyOp u) := by
    rw [width];exact prepFirst a (by unfold a;split <;> simp) u fix.zero _ fix.pred pre.pos (by omega)
  have src : srcReg r.count.stage = 19 := by rw [stage];split <;> decide
  have dst : Scatter.dest r.store.stage = 20 := by rw [store,stage];split <;> decide
  have pred : lenReg r.store.stage = a := by rw [store,stage];unfold a;split <;> rfl
  obtain ⟨t,path,boot⟩ := launch_prepared _ _ cert _ _ head u pc fix.live _ (by simp [firstOps,six,applyOp,S.put,S.ptr]) prep fix.len
    (by omega) pre.pos (by rw [src,fix.src];omega) fix.small
  have addr := (boot.keep 19 (by decide)).trans fix.src
  have base := (boot.keep 21 (by decide)).trans fix.hist
  have full := (boot.keep 23 (by decide)).trans fix.full
  have low : Low r.count (active xs) t ∧ Low r.rest (active xs) t ∧
      Low r.store (active xs) t ∧ Low r.tail (active xs) t := by
    cases h : dense xs
    · have all := masks h
      simp only [List.all_cons,Bool.and_eq_true,Bool.not_eq_true',List.all_nil,and_true] at all
      obtain ⟨a1,a2,a3,a4⟩ := all
      simp [Low,a1,a2,a3,a4]
    · have eq := (boot.keep 26 (by decide)).trans (fix.low h)
      simp [Low,eq]
  have regs : Registers r.count l (active xs) t := ⟨by rw [src];exact addr,base,full,low.1⟩
  refine ⟨t,path,⟨boot.sp,boot.calls,fun j a _ => boot.keep j (by omega)⟩,⟨pre.len,pre.words,fun x hx => by rw [stage,← pre.bins];exact first_fit xs x (pre.words x hx)⟩,
    pre.dst,pre.pos,Nat.mul_div_le _ _,regs,?_,?_,low.2,(boot.keep 22 (by decide)).trans fix.len,
    ?_,by rw [dst,boot.keep 20 (by decide)];exact fix.dst,?_,?_,?_,by rw [boot.ram];exact fix.view⟩
  · intro zero
    obtain ⟨back,off,ptr,bnd⟩ := boot.tiny zero
    have tn := cert.2.2.1.2.2.1
    rw [src,fix.src] at ptr
    exact ⟨⟨by simp [Nat.ne_of_gt pre.pos,back],boot.live,base,full,low.2.1,
      fun _ => ⟨off,ptr⟩,fun ne => False.elim (ne tn)⟩,bnd⟩
  · intro nz
    obtain ⟨back,ready,small⟩ := boot.big nz
    rw [src,fix.src] at ready
    exact ⟨back,boot.live,regs,ready,small⟩
  · rw [pred,boot.keep a (by unfold a;split <;> decide)];exact fix.pred
  · rw [← pre.bins];unfold numBins;split <;> omega
  · rw [mode,boot.keep 25 (by decide)];exact fix.dyn
  · rw [mode,← pre.bins];intro h;simp [numBins,h]

def pickRoute (sparse full : Route) (xs : List Nat) := if dense xs then full else sparse

theorem connect (img : Image) (e : Env) (b : Boot) (mask : Mask.Code) (sparse full : Route)
    (v : b.Valid img mask sparse full) (sp : sparse.Valid (program img e))
    (de : full.Valid (program img e)) (z : Scatter.Target l) (xs : List Nat)
    (s : S) (pre : InputState z e xs s) (pc : s.pc = mask.tail.next)
    (meas : Mask.acc s = measure xs) :
    let r := pickRoute sparse full xs
    ∃ t, steps (program img e) (b.cost (dense xs) r l.len) s = some t ∧
      Control s t (allocations xs s) ∧ Entry r z (active xs) xs t (l.len/r.count.n) := by
  have n := pre.len
  have pos := pre.pos
  have cap := l.bound
  have tmp := pre.tmp
  have space := z.bound
  obtain ⟨u,path,loc,chosen⟩ := choose_run img e b mask sparse full v xs s pc pre.live meas
    (pre.size.trans n.symm) (by omega) (by omega) pre.nonnull.1 (by omega)
  obtain ⟨_,_,_,_,_,a,c,_,missing,diff⟩ := v
  let r := pickRoute sparse full xs
  have init : (b.pick (dense xs)).Valid (program img e) r (dense xs) img.calloc := by
    unfold Init.Valid CallSite.Valid Head.Body Piece.Valid at a c ⊢
    simp only [block_ext (program img ⟨0,0,fun _ => 0⟩) (program img e) rfl] at a c
    unfold r pickRoute Boot.pick
    cases dense xs
    · simpa only [Bool.false_eq_true,if_false] using a
    · exact c
  have cert : r.Valid (program img e) := by unfold r pickRoute;split <;> assumption
  obtain ⟨w,alloc,back,ctrl,ready⟩ := allocate _ _ _ _ z xs s _ pre init missing diff loc chosen
  obtain ⟨t,last,aux,entry⟩ := start _ _ _ _ cert z xs s w pre init back ready
  refine ⟨t,?_,⟨aux.sp.trans ctrl.sp,aux.callsEq.trans ctrl.callsEq,fun j a b =>
    (aux.keep j a b).trans (ctrl.keep j a b)⟩,entry⟩
  dsimp only [Boot.cost]
  rw [steps_add, Nat.add_assoc _ (b.pick (dense xs)).alloc.cost,steps_add,path,Option.some_bind,alloc]
  exact last
end A64.ISA.Pass
