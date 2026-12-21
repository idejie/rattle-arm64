import A64Launch
namespace A64.ISA.Pass
open A64.Data Radix Count

structure Bridge where
  reset : Piece
  head : Head

def Bridge.Valid (img : Image) (r next : Route) (b : Bridge) :=
  let p := program img ⟨0,0,fun _ => 0⟩
  r.exit.skip = b.reset.pc ∧ r.tail.exitPC = b.reset.pc ∧
  ClearCode img b.reset r.link.scan.dense ∧ b.reset.next = b.head.branch.pc ∧
  b.head.Valid p next ∧ r.link.scan.dense = next.link.scan.dense ∧
  Scatter.dest r.store.stage = srcReg next.count.stage ∧
  srcReg r.count.stage = Scatter.dest next.store.stage ∧
  lenReg r.store.stage = lenReg next.store.stage ∧ r.count.stage = r.store.stage ∧
  next.count.stage = next.store.stage ∧
  [next.count,next.rest,next.store,next.tail].all (fun a => !(a.data.any usesLow)) = true

def Bridge.cost (b : Bridge) (next : Route) (len : Nat) :=
  b.reset.body.length+1+1+b.head.cost next len

variable {l : Count.Layout}

def swap (z : Scatter.Target l) (ram : Bank) (same : z.len = l.len) : Count.Layout :=
  ⟨z.dst,l.hist,l.len,l.bins,ram,by have := z.bound;have := z.src;omega,
    l.endH,by have := z.hist;omega⟩

def flip (z : Scatter.Target l) (ram : Bank) (same : z.len = l.len) :
    Scatter.Target (swap z ram same) :=
  ⟨l.src,l.len,⟨z.aligned.2.1,z.aligned.1,z.aligned.2.2⟩,l.bound,
    by simp only [swap];have := z.src;omega,by simp only [swap];have := l.sep;omega⟩

def values (z : Scatter.Target l) (d : Nat → Nat) (xs : List Nat) :=
  countingPass d xs (initialBuf z d xs).2

theorem handoff (img : Image) (e : Env) (r next : Route) (b : Bridge)
    (cert : b.Valid img r next) (v : next.Valid (program img e))
    (z : Scatter.Target l) (m : Word) (xs : List Nat) (s : S) (k : Nat)
    (pre : Entry r z m xs s k) (maxBins : l.bins ≤ 65536)
    (fits : ∀ x ∈ xs, digit next.count.stage m x < l.bins)
    (t : S) (pc : t.pc = r.endPC l.len) (live : t.trap = false) (high : High s t)
    (out : Scatter.Final z (digit r.store.stage m) xs [] xs
      (initialBuf z (digit r.store.stage m) xs) t) :
    ∃ u, steps (program img e) (b.cost next l.len) t = some u ∧ SafeRegs s u ∧
      u.sp = t.sp ∧ u.calls = .bzero l.hist (l.bins*8) :: t.calls ∧
      Outside l.hist l.bins t u ∧
      Entry next (flip z u.ram pre.same) m (values z (digit r.store.stage m) xs)
        u (l.len/next.count.n) := by
  obtain ⟨a,c,reset,join,head,dense,src,dst,pred,stage,st,noLow⟩ := cert
  rw [Route.endPC,a,c,ite_self] at pc
  obtain ⟨w,path,loc,ok,sp,calls,keep,small,bins,frame⟩ := reset_run img e _ _ reset
    l.hist l.bins t pc live l.endH ((high 21 (by decide)).trans pre.regs.hist) maxBins
    (by rw [high 25 (by decide)];exact pre.dense) pre.sparse
  have regs : SafeRegs s w := fun i lo hi => (keep i lo hi).trans (high i lo)
  have h : b.head.Valid (program img e) next := by
    unfold Head.Valid Head.Body Piece.Valid at head ⊢
    simp only [block_ext (program img ⟨0,0,fun _ => 0⟩) (program img e) rfl] at head
    exact head
  have pred' : w.get (lenReg next.count.stage) = l.len-1 := by
    rw [st,← pred,regs _ (by unfold lenReg;split <;> decide) (by unfold lenReg;split <;> decide)]
    exact pre.pred
  have len := (regs 22 (by decide) (by decide)).trans pre.len
  have base : w.get (srcReg next.count.stage) = z.dst := by
    rw [← src,regs _ (by unfold Scatter.dest;omega) (by unfold Scatter.dest;omega)]
    exact pre.dst
  have cap := l.bound
  have space := z.bound
  obtain ⟨u,run,start⟩ := launch _ _ v _ h w (loc.trans join) ok _ pred' len
    (by omega) pre.nonzero (by rw [base];omega) (fun i _ hi => small i (by omega))
  have saved : SafeRegs s u := fun i lo hi => (start.keep i lo).trans (regs i lo hi)
  have base' := (start.keep _ (by unfold srcReg;omega : 18 ≤ srcReg next.count.stage)).trans base
  simp only [List.all_cons,Bool.and_eq_true,Bool.not_eq_true',List.all_nil,and_true] at noLow
  obtain ⟨l1,l2,l3,l4⟩ := noLow
  have register : Registers next.count (swap z u.ram pre.same) m u :=
    ⟨base',(saved 21 (by decide) (by decide)).trans pre.regs.hist,
      (saved 23 (by decide) (by decide)).trans pre.regs.mask,by simp [l1]⟩
  let d := digit r.store.stage m
  have good : ∀ x ∈ xs, d x < l.bins := by unfold d;rw [← stage];exact pre.data.fits
  have perm : (values z d xs).Perm xs := by
    rw [values,counting_eq _ _ _ _ good]
    simpa only [List.filter_eq_self.mpr (fun x hx => decide_eq_true (good x hx))] using
      bucket_perm d xs l.bins
  have size := pre.data.size
  have same := pre.same
  refine ⟨u,by rw [Bridge.cost,steps_add,path];exact run,saved,
    start.sp.trans sp,start.calls.trans calls,fun a ha => by rw [start.ram];exact frame a ha,
    ⟨perm.length_eq.trans size,fun x hx => pre.data.words x (perm.mem_iff.mp hx),
      fun x hx => fits x (perm.mem_iff.mp hx)⟩,rfl,pre.nonzero,Nat.mul_div_le _ _,register,
      ?_,?_,⟨by simp [Low,l2],by simp [Low,l3],by simp [Low,l4]⟩,
      (start.keep 22 (by decide)).trans len,?_,?_,pre.bins,?_,?_,?_⟩
  · intro zero
    obtain ⟨back,off,ptr,bnd⟩ := start.tiny zero
    have tn := v.2.2.1.2.2.1
    exact ⟨⟨by simp [swap,show l.len ≠ 0 from Nat.ne_of_gt pre.nonzero,back],start.live,
      register.hist,register.mask,by simp [l2],fun _ => ⟨off,ptr.trans base⟩,
      fun ne => False.elim (ne tn)⟩,bnd⟩
  · intro nz
    obtain ⟨back,ready,bnd⟩ := start.big nz
    rw [base] at ready
    exact ⟨back,start.live,register,ready,bnd⟩
  · rw [← st,start.keep _ (by unfold lenReg;split <;> decide)];exact pred'
  · rw [← dst,saved _ (by unfold srcReg;omega) (by unfold srcReg;omega)];exact pre.regs.src
  · rw [← dense,saved 25 (by decide) (by decide)];exact pre.dense
  · rw [← dense];exact pre.sparse
  · refine ⟨?_,fun i hi => by rw [start.ram];exact bins i hi,fun _ _ => by decide,fun _ _ => rfl⟩
    intro i hi
    change i < l.len at hi
    have sep := z.hist
    simp only [swap,start.ram]
    rw [frame _ (by omega),out.2.1.cells i (by omega)]
    simp [values,countingPass,initialBuf,source,d,show i < xs.length by omega]

end A64.ISA.Pass

namespace A64.ISA.Pass
open A64.Data Radix Count

/-- A single machine trace spanning two passes and the physical runtime
    call between them. The intermediate entry invariant is derived. -/
theorem pair_result (img : Image) (e : Env) (r next : Route) (b : Bridge)
    (v : r.Valid (program img e)) (w : next.Valid (program img e))
    (cert : b.Valid img r next) {l : Count.Layout} (z : Scatter.Target l)
    (m : Word) (xs : List Nat) (s : S) (k : Nat)
    (pre : Entry r z m xs s k) (maxBins : l.bins ≤ 65536)
    (fits : ∀ x ∈ xs, digit next.count.stage m x < l.bins) :
    let ys := values z (digit r.store.stage m) xs
    let d := digit next.store.stage m
    let j := l.len/next.count.n
    ∃ u t, steps (program img e) (r.cost k l.bins l.len+b.cost next l.len) s = some u ∧
      Entry next (flip z u.ram pre.same) m ys u j ∧
      steps (program img e) (r.cost k l.bins l.len+b.cost next l.len+next.cost j l.bins l.len)
        s = some t ∧ t.pc = next.endPC l.len ∧ t.trap = false ∧ SafeRegs s t ∧
      Scatter.Final (flip z u.ram pre.same) d ys [] ys (initialBuf (flip z u.ram pre.same) d ys) t := by
  obtain ⟨mid,path,pc,ok,high,out⟩ := result _ r v z m xs s k pre
  obtain ⟨u,edge,regs,_,_,_,pre'⟩ := handoff img e r next b cert w z m xs s k pre maxBins fits mid pc ok high out
  obtain ⟨t,last,exit,live,save,final⟩ := result _ _ w _ _ _ _ _ pre'
  have start := steps_add (program img e) (r.cost k l.bins l.len) (b.cost next l.len) s
  rw [path,Option.some_bind,edge] at start
  refine ⟨u,t,start,pre',by rw [steps_add,start];exact last,exit,live,?_,final⟩
  intro i lo hi
  rw [save i lo]
  exact regs i lo hi
end A64.ISA.Pass
