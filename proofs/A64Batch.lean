import A64Enter
namespace A64.ISA.Pass
open A64.Data Radix Count

def front (l : Count.Layout) (n : Nat) (fit : n ≤ l.len) : Count.Layout :=
  ⟨l.src,l.hist,n,l.bins,l.original,by have := l.bound;omega,l.endH,by have := l.sep;omega⟩

def target {l : Count.Layout} (z : Scatter.Target l) (n : Nat) (fit : n ≤ l.len) :
    Scatter.Target (front l n fit) :=
  ⟨z.dst,z.len,z.aligned,z.bound,by have := z.src; simp only [front];omega,z.hist⟩

def High (s t : S) := ∀ i, 18 ≤ i → t.get i = s.get i

structure Registers (r : Count.Route) (l : Count.Layout) (m : Word) (s : S) : Prop where
  src : s.get (srcReg r.stage) = l.src
  hist : s.get 21 = l.hist
  mask : s.get 23 = m.toNat
  low : r.data.any usesLow = true → s.get 26 = m.toNat%2^32

structure Batch (r : Count.Route) (l : Count.Layout) (m : Word) (s : S) (n rem : Nat) : Prop where
  pc : s.pc = r.pc
  live : s.trap = false
  regs : Registers r l m s
  ready : Ready r s l.src n rem
  small : ∀ i, 13 ≤ i → i ≤ 17 → s.get i < M

theorem negative (done : Nat) (cap : done < M) :
    (minus 0 done + done)%M = 0 ∧ minus 0 done < M := by unfold minus M at *;omega

def Pieces (r : Count.Route) (b : Split) (t : Count.Route) (k rem : Nat) :=
  k*(r.ops.length+1)+b.cost rem+rem*(t.ops.length+1)

theorem count_run (p : Program) (r t : Count.Route) (b : Split)
    (v : r.Valid p) (w : t.Valid p) (link : b.Valid p r t) (width : r.n ≠ 3)
    (skip : b.skip = t.exitPC) (l : Count.Layout) (m : Word) (xs ys : List Nat) (k : Nat) (size : xs.length = r.n*k)
    (nonempty : 0 < xs.length) (s : S) (input : Input r l m (xs++ys))
    (pre : Batch r l m s xs.length ys.length)
    (low : t.data.any usesLow = true → s.get 26 = m.toNat%2^32)
    (view : View l (source (xs++ys)) (fun _ => 0) s.ram) :
    ∃ u, steps p (Pieces r b t k ys.length) s = some u ∧ u.pc = t.exitPC ∧
      u.trap = false ∧ High s u ∧ Bounded t u ∧
      (∀ i, i < l.bins → u.ram.get (l.hist+i*8) = count (digit r.stage m) (xs++ys) i) ∧
      ∀ a, a < l.hist ∨ l.hist+l.bins*8 ≤ a → u.ram.get a = l.original.get a := by
  have total := input.size
  rw [List.length_append] at total
  have fit : xs.length ≤ l.len := by omega
  have cap := l.bound
  have tn := link.2.2.1
  have st := link.2.1
  have ne : r.n ≠ 1 := by have := link.1;omega
  have regs := pre.regs
  have neg := negative xs.length (by omega)
  obtain ⟨addr,stop,zero⟩ := pre.ready.2.2.2 width
  have cur : Count.Cursor r (front l _ fit) m s := by
    refine ⟨by simpa [front,show xs.length ≠ 0 by omega] using pre.pc,pre.live,regs.hist,regs.mask,regs.low,
      fun h => False.elim (ne h),fun _ => ⟨addr,?_,by rw [stop];exact neg.2⟩⟩
    rw [zero,stop]; exact neg.1.symm
  have buf : View (front l _ fit) (source xs) (fun _ => 0) s.ram := by
    refine ⟨?_,view.bins,view.words,view.frame⟩
    intro i hi
    change i < xs.length at hi
    simpa [source,List.getElem?_append_left hi] using view.keys i (by omega)
  have a : Input r (front l _ fit) m xs :=
    ⟨rfl,fun x hx => input.words x (List.mem_append_left _ hx),
      fun x hx => input.fits x (List.mem_append_left _ hx)⟩
  have safe (i : Nat) := Scatter.room (digit r.stage m) xs i
  obtain ⟨u,path,pc,ok,bins,carry,bnd,endval,frame⟩ := Count.result p r v _ m xs _ s a cur buf
    (by simpa [Bounded,scratch,ne] using (show ∀ i, 13 ≤ i ∧ i ≤ 17 → s.get i < M from
      fun i hi => pre.small i hi.1 hi.2)) k size (fun j => by have := safe j;omega)
  simp only [front,Nat.zero_add] at bins frame
  have split := exit_state r s u _ _ _ ne pre.ready regs.src carry (fun e => False.elim (width e))
    (fun _ => (endval ne).1)
  obtain ⟨q,next,loc,live,keep,off,ptr,small⟩ := transfer p r t b link u _ _ _ pc ok split (by omega)
  have high : High s q := fun i hi =>
    (keep.2 i (by omega) (by omega)).trans (carry i (Or.inl hi))
  have left : l.len-xs.length = ys.length := by omega
  rw [skip] at loc
  by_cases empty : ys.length = 0
  · have nil := List.eq_nil_of_length_eq_zero empty
    subst ys
    have bh : Bounded t q := by
      intro i hi
      simp [scratch,tn] at hi
      by_cases ten : i = 10
      · subst i; exact small
      rw [keep.2 i (by omega) ten]
      by_cases h : i = 11
      · subst i;exact (endval ne).2
      by_cases h : i = 12
      · subst i;rw [carry 12 (by unfold Saved;omega),stop];exact neg.2
      exact bnd i (by unfold scratch;split <;> omega)
    refine ⟨q,?_,by simpa using loc,live,high,bh,?_,?_⟩
    · simp only [Pieces,List.length_nil,Nat.zero_mul,Nat.add_zero,steps_add,path,Option.some_bind];exact next
    · rw [keep.1,List.append_nil];exact bins
    · rw [keep.1];exact frame
  have tail : Count.Cursor t (l.drop _ fit) m q := by
    refine ⟨by simpa [Count.Layout.drop,left] using loc,live,(high 21 (by decide)).trans regs.hist,
      (high 23 (by decide)).trans regs.mask,fun h => (high 26 (by decide)).trans (low h),
      fun _ => ⟨by simpa [Count.Layout.drop,left] using off,?_⟩,fun e => False.elim (e tn)⟩
    exact ptr empty
  have mem : View (l.drop _ fit) (source ys) (count (digit r.stage m) xs) q.ram := by
    rw [keep.1]
    refine ⟨?_,bins,fun i _ => by have := safe i;omega,frame⟩
    intro i hi
    simp only [Count.Layout.drop,left] at hi
    have sep := l.sep
    simp only [Count.Layout.drop,show l.src+xs.length*8+i*8 = l.src+(xs.length+i)*8 by omega]
    rw [frame _ (by omega),← view.frame _ (by omega),view.keys _ (by omega)]
    simp [source,List.getElem?_append_right,Nat.add_sub_cancel_left]
  have sourceTail : Input t (l.drop _ fit) m ys :=
    ⟨left.symm,fun x hx => input.words x (List.mem_append_right _ hx),
      fun x hx => by rw [← st];exact input.fits x (List.mem_append_right _ hx)⟩
  have bound : Bounded t q := by
    intro i hi
    simp [scratch,tn] at hi
    by_cases ten : i = 10
    · subst i;exact small
    rw [keep.2 i (by omega) ten]
    by_cases h : i = 11
    · subst i
      exact (endval ne).2
    by_cases h : i = 12
    · subst i;rw [carry 12 (by unfold Saved;omega),stop];exact neg.2
    exact bnd i (by unfold scratch;split <;> omega)
  have add (i : Nat) : count (digit r.stage m) xs i + count (digit t.stage m) ys i =
      count (digit r.stage m) (xs++ys) i := by simp [← st,Radix.count_eq,Radix.group,List.filter_append]
  obtain ⟨z,last,back,alive,hist,g,small',_,out⟩ := Count.result p t w _ m ys _ q sourceTail
    tail mem bound ys.length (by simp [Count.Layout.drop,tn,left]) (fun i => by
      rw [add];have := Scatter.room (digit r.stage m) (xs++ys) i;rw [List.length_append] at this;omega)
  exact ⟨z,by rw [Pieces,steps_add,steps_add,path,Option.some_bind,next];exact last,
    back,alive,fun i hi => (g i (Or.inl hi)).trans (high i hi),small',
    fun i hi => (hist i hi).trans (add i),out⟩
end A64.ISA.Pass
