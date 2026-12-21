import A64Batch
namespace A64.ISA.Pass
open A64.Data Radix Count

def InRange (r : Count.Route) := r.pc+(r.ops.length+1)*4 < M

def Stored {l : Count.Layout} (z : Scatter.Target l) (d : Nat → Nat) (xs : List Nat)
    (buf : Buffers) (u : S) :=
  Scatter.Output z (xs.foldl (update true d) buf).2 u.ram ∧
  ∀ i, i < l.bins → u.ram.get (l.hist+i*8) = (xs.foldl (update true d) buf).1 i

theorem store_run (p : Program) (r t : Count.Route) (b : Split)
    (v : Scatter.Valid p r) (w : Scatter.Valid p t) (link : b.Valid p r t)
    (fr : InRange r) (ft : InRange t) {l : Count.Layout} (z : Scatter.Target l)
    (m : Word) (xs ys : List Nat) (k : Nat) (size : xs.length = r.n*k)
    (nonempty : 0 < xs.length) (s : S) (input : Input r l m (xs++ys))
    (pre : Batch r l m s xs.length ys.length) (dst : s.get (Scatter.dest r.stage) = z.dst)
    (low : t.data.any usesLow = true → s.get 26 = m.toNat%2^32)
    (buf : Buffers) (view : Scatter.Memory z (xs++ys) buf s)
    (boundedMid : ∀ i, (xs.foldl (update true (digit r.stage m)) buf).1 i < M)
    (safe : WritesInBounds (digit r.stage m) z.len (xs++ys) buf.1) :
    ∃ u, steps p (Pieces r b t k ys.length) s = some u ∧
      u.pc = (if ys.length = 0 then b.skip else t.exitPC) ∧
      u.trap = false ∧ High s u ∧ Stored z (digit r.stage m) (xs++ys) buf u := by
  have total := input.size
  rw [List.length_append] at total
  have fit : xs.length ≤ l.len := by omega
  have cap := l.bound
  have tn := link.2.2.1
  have st := link.2.1
  have ne : r.n ≠ 1 := by rcases link.1 with e|e|e <;> omega
  have regs := pre.regs
  have neg := negative xs.length (by omega)
  have cur : Scatter.Cursor r (target z _ fit) m s := by
    refine ⟨by simpa [front,show xs.length ≠ 0 by omega] using pre.pc,pre.live,regs.hist,
      regs.mask,regs.low,dst,fun h => False.elim (ne h),?_,?_⟩
    · intro e
      obtain ⟨a,h,c⟩ := pre.ready.2.2.2 (by omega)
      simp [front,e,bias] at a
      exact ⟨a,by rw [c,h]; exact neg.1.symm,by rw [h]; exact neg.2⟩
    · intro e
      obtain ⟨a,h,c,_⟩ := pre.ready.2.2.1 e
      exact ⟨a,by simp [front,c,h],by rw [h];omega⟩
  have bufView : Scatter.Memory (target z _ fit) xs buf s := by
    have a := view.sourceView
    refine ⟨⟨?_,a.bins,a.words,a.frame⟩,⟨view.output.cells,view.output.frame⟩⟩
    intro i hi
    change i < xs.length at hi
    simpa [source,List.getElem?_append_left hi,Scatter.snapshot,front] using
      a.keys i (by simp [Scatter.snapshot];omega)
  have a : Input r (front l _ fit) m xs :=
    ⟨rfl,fun x hx => input.words x (List.mem_append_left _ hx),
      fun x hx => input.fits x (List.mem_append_left _ hx)⟩
  have span := z.bound
  have part := Scatter.safe_split _ _ (by omega : z.len < M) (xs++ys) buf safe xs.length
  rw [List.drop_left,List.take_left] at part
  have first : WritesInBounds (digit r.stage m) z.len xs buf.1 := by
    clear part
    generalize buf.1 = h at safe ⊢
    clear size nonempty pre input fit total cur bufView a neg boundedMid view
    induction xs generalizing h with
    | nil => trivial
    | cons x xs ih => exact ⟨safe.1,ih _ safe.2⟩
  obtain ⟨u,trace,pc,ok,bins,out,carry,bnd,three,five⟩ := Scatter.loop p r v fr _ m xs buf s
    a cur bufView first (fun i hi => pre.small i (by simp [scratch,ne] at hi;omega) hi.2) k size
  have path := (trace.enough _ (Nat.lt_succ_self _)).1
  have alt (h : r.n ≠ 3) : r.n = 5 := by rcases v.2.1 with e|e|e <;> omega
  have split := exit_state r s u _ _ _ ne pre.ready regs.src carry (fun e => (three e).1)
    (fun e => (five (alt e)).1)
  obtain ⟨q,next,loc,live,keep,off,ptr,small⟩ := transfer p r t b link u _ _ _ pc ok split (by omega)
  have high : High s q := fun i hi =>
    (keep.2 i (by omega) (by omega)).trans (carry i (Or.inl hi))
  have left : l.len-xs.length = ys.length := by omega
  by_cases empty : ys.length = 0
  · have nil := List.eq_nil_of_length_eq_zero empty
    subst ys
    refine ⟨q,?_,by simpa using loc,live,high,?_⟩
    · simp only [Pieces,List.length_nil,Nat.zero_mul,Nat.add_zero,steps_add,path,Option.some_bind];exact next
    · simp only [Stored,List.append_nil,keep.1];exact ⟨⟨out.cells,out.frame⟩,bins⟩
  have tail : Scatter.Cursor t (z.drop _ fit) m q := by
    refine ⟨by simpa [Count.Layout.drop,left,empty] using loc,live,(high 21 (by decide)).trans regs.hist,
      (high 23 (by decide)).trans regs.mask,fun h => (high 26 (by decide)).trans (low h),
      ?_,fun _ => ⟨by simpa [Count.Layout.drop,left] using off,ptr empty⟩,
      fun e => False.elim (by omega),fun e => False.elim (by omega)⟩
    rw [← st,high _ (by unfold Scatter.dest;omega)];exact dst
  let mid := xs.foldl (update true (digit r.stage m)) buf
  have mem : Scatter.Memory (z.drop _ fit) ys mid q := by
    refine ⟨⟨?_,?_,?_,fun _ _ => rfl⟩,?_⟩
    · intro i hi
      simp only [Scatter.snapshot,Count.Layout.drop,left] at hi
      have sep := l.sep
      have sep' := z.src
      have same := out.frame (l.src+(xs.length+i)*8) (by
        simp only [Scatter.outside,front,target];omega)
      have src := view.output.frame (l.src+(xs.length+i)*8) (by unfold Scatter.outside;omega)
      have key := view.sourceView.keys (xs.length+i) (by simp only [Scatter.snapshot];omega)
      simp only [Scatter.snapshot,Count.Layout.drop,keep.1,
        show l.src+xs.length*8+i*8 = l.src+(xs.length+i)*8 by omega]
      rw [same]; change l.original.get _ = _
      rw [← src];simpa [Scatter.snapshot,source,List.getElem?_append_right,Nat.add_sub_cancel_left] using key
    · rw [keep.1];exact bins
    · intro i hi; exact boundedMid i
    · rw [keep.1];exact ⟨out.cells,out.frame⟩
  have sourceTail : Input t (l.drop _ fit) m ys :=
    ⟨left.symm,fun x hx => input.words x (List.mem_append_right _ hx),
      fun x hx => by rw [← st];exact input.fits x (List.mem_append_right _ hx)⟩
  have bound : Bounded t q := by
    intro i hi
    simp [scratch,tn] at hi
    by_cases ten : i = 10
    · subst i;exact small
    rw [keep.2 i (by omega) ten]
    by_cases hi' : 13 ≤ i
    · exact bnd i (by unfold scratch;split <;> omega)
    by_cases e : r.n = 3
    · by_cases h : i = 12
      · subst i;exact (three e).2
      have : i = 11 := by omega
      rw [this,carry 11 (by unfold Saved;omega),(pre.ready.2.2.1 e).2.1];omega
    · by_cases h : i = 11
      · subst i;exact (five (alt e)).2
      have : i = 12 := by omega
      rw [this,carry 12 (by unfold Saved;omega),(pre.ready.2.2.2 e).2.1];exact neg.2
  obtain ⟨last,run,back,alive,hist,g,hg,_⟩ := Scatter.loop p t w ft _ m ys mid q sourceTail
    tail mem (by rw [← st];exact part.2) bound ys.length (by simp [Count.Layout.drop,tn,left])
  have lastPath := (run.enough _ (Nat.lt_succ_self _)).1
  refine ⟨last,by rw [Pieces,steps_add,steps_add,path,Option.some_bind,next];exact lastPath,
    by simpa [empty] using back,alive,fun i hi => (hg i (Or.inl hi)).trans (high i hi),?_⟩
  rw [← st] at hist g
  simp only [Stored,List.foldl_append]
  exact ⟨⟨g.cells,g.frame⟩,hist⟩
end A64.ISA.Pass
