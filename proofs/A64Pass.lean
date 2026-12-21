import A64Bypass
namespace A64.ISA.Pass
open A64.Data Radix Count

variable {l : Count.Layout}

def Route.countCost (r : Route) (k len : Nat) :=
  if k = 0 then len*(r.rest.ops.length+1)
  else Pieces r.count r.split r.rest k (len-r.count.n*k)

def Route.cost (r : Route) (k bins len : Nat) :=
  r.countCost k len + r.link.start.body.length +
    bins*(r.link.scan.body.length+1) +
    (if len < r.store.n then shortCost r r.short + len*(r.tail.ops.length+1) else
    (r.dispatch.branch.body.length+1+r.dispatch.setup.body.length) +
    Pieces r.store r.exit r.tail (len/r.store.n) (len%r.store.n))

def Route.endPC (r : Route) (len : Nat) :=
  if len%r.store.n = 0 then r.exit.skip else r.tail.exitPC

def Low (r : Count.Route) (m : Word) (s : S) :=
  r.data.any usesLow = true → s.get 26 = m.toNat%2^32

structure Entry (r : Route) (z : Scatter.Target l) (m : Word) (xs : List Nat)
    (s : S) (k : Nat) : Prop where
  data : Input r.count l m xs
  same : z.len = l.len
  nonzero : 0 < l.len
  fit : r.count.n*k ≤ l.len
  regs : Registers r.count l m s
  scalar : k = 0 → Count.Cursor r.rest l m s ∧ Bounded r.rest s
  batch : k ≠ 0 → Batch r.count l m s (r.count.n*k) (l.len-r.count.n*k)
  masks : Low r.rest m s ∧ Low r.store m s ∧ Low r.tail m s
  len : s.get 22 = l.len
  pred : s.get (lenReg r.store.stage) = l.len-1
  dst : s.get (Scatter.dest r.store.stage) = z.dst
  bins : 0 < l.bins
  dense : r.link.scan.dense = true → s.get 25+8 = l.bins*8
  sparse : r.link.scan.dense = false → l.bins = 2048
  mem : View l (source xs) (fun _ => 0) s.ram

def initialBuf (z : Scatter.Target l) (d : Nat → Nat) (xs : List Nat) : Buffers :=
  (scan (count d xs),fun i => l.original.get (z.dst+i*8))

theorem counted (p : Program) (r : Route) (v : r.Valid p) (z : Scatter.Target l)
    (m : Word) (xs : List Nat) (s : S) (k : Nat) (pre : Entry r z m xs s k) :
    ∃ u, steps p (r.countCost k l.len) s = some u ∧ u.pc = r.rest.exitPC ∧
      u.trap = false ∧ High s u ∧ Bounded r.rest u ∧
      (∀ i, i < l.bins → u.ram.get (l.hist+i*8) = count (digit r.store.stage m) xs i) ∧
      ∀ a, a < l.hist ∨ l.hist+l.bins*8 ≤ a → u.ram.get a = l.original.get a := by
  obtain ⟨a,b,c,_,_,_,_,_,_,_,_,_,_,_,_,skip,width,stage⟩ := v
  have sz := pre.data.size
  by_cases zero : k = 0
  · obtain ⟨cur,bnd⟩ := pre.scalar zero
    have right := c.2.1
    have input : Input r.rest l m xs :=
      ⟨sz,pre.data.words,by rw [← right];exact pre.data.fits⟩
    have cap := l.bound
    obtain ⟨u,path,pc,ok,h,carry,small,_,frame⟩ := Count.result _ _ b l m xs _ s input cur pre.mem
      bnd l.len (by simp [c.2.2.1]) (fun j => by
        have := Scatter.room (digit r.rest.stage m) xs j;omega)
    simp only [Nat.zero_add,← right,stage] at h
    exact ⟨u,by simpa [Route.countCost,zero] using path,pc,ok,fun i hi => carry i (Or.inl hi),small,h,frame⟩
  have pos : 0 < r.count.n*k := Nat.mul_pos (by rcases c.1 with h|h|h <;> omega) (by omega)
  have fit := pre.fit
  have cut := List.take_append_drop (r.count.n*k) xs
  have size : (xs.take (r.count.n*k)).length = r.count.n*k := by simp [sz,Nat.min_eq_left fit]
  have rem : (xs.drop (r.count.n*k)).length = l.len-r.count.n*k := by simp [sz]
  obtain ⟨u,path,pc,ok,high,small,bins,frame⟩ := count_run p _ _ _ a b c width skip l m
    (xs.take (r.count.n*k)) (xs.drop (r.count.n*k)) k size (by rw [size];exact pos)
    s (by rw [cut];exact pre.data) (by rw [size,rem];exact pre.batch zero)
    pre.masks.1 (by rw [cut];exact pre.mem)
  rw [cut,stage] at bins
  rw [rem] at path
  exact ⟨u,by rw [Route.countCost,if_neg zero];exact path,pc,ok,high,small,bins,frame⟩

theorem histogram (p : Program) (r : Route) (v : r.Valid p) (z : Scatter.Target l)
    (m : Word) (xs : List Nat) (s : S) (k : Nat) (pre : Entry r z m xs s k) :
    let d := digit r.store.stage m
    ∃ q, steps p (r.countCost k l.len+r.link.start.body.length+
      l.bins*(r.link.scan.body.length+1)) s = some q ∧ q.pc = r.dispatch.branch.pc ∧
      q.trap = false ∧ High s q ∧ (∀ i, 11 ≤ i → i ≤ 17 → q.get i < M) ∧
      Scatter.Memory z xs (initialBuf z d xs) q := by
  obtain ⟨u,path,pc,ok,high,small,bins,frame⟩ := counted p r v z m xs s k pre
  obtain ⟨_,_,c,e,f,g,_,_,_,_,_,_,_,_,_,_,_,stage⟩ := v
  have sz := pre.data.size
  let h := count (digit r.store.stage m) xs
  obtain ⟨w,initPath,state,keep,mem,eleven⟩ := init p _ f u l.hist l.bins h (pc.trans e) ok pre.bins l.endH
    ((high 21 (by decide)).trans pre.regs.hist) (by rw [high 25 (by decide)];exact pre.dense) bins
  have limit (i : Nat) : scan h i < M := by
    have := Scatter.room (digit r.store.stage m) xs i
    have := l.bound
    unfold h;omega
  obtain ⟨q,scanned,inv,saved,out,valid11⟩ := scan_run p _ f.2.2 _ _ h l.endH pre.sparse
    (fun i _ => limit i) _ state l.bins (Nat.le_refl _)
  have outside (i : Nat) (hi : i < l.hist ∨ l.hist+l.bins*8 ≤ i) :
      q.ram.get i = l.original.get i := by rw [out i hi,mem,frame i hi]
  have regs (i : Nat) (hi : 12 ≤ i) := (saved i hi).trans (keep i hi)
  refine ⟨q,by rw [steps_add,steps_add,path,Option.some_bind,initPath,Option.some_bind];exact scanned,
    by simpa [g] using inv.1,inv.2.1,fun i hi => (regs i (by omega)).trans (high i hi),
    ?_,
    ⟨⟨?_,?_,fun i _ => limit i,fun _ _ => rfl⟩,⟨?_,fun i hi => outside i hi.1⟩⟩⟩
  · intro i hi hj
    by_cases eq : i = 11
    · subst i;apply valid11;rw [eleven];exact small 11 (by simp [scratch,c.2.2.1])
    rw [regs i (by omega)];exact small i (by simp [scratch,c.2.2.1,hi,hj];omega)
  · intro i hi
    change i < l.len at hi
    have := l.sep
    exact (outside _ (by omega : l.src+i*8 < l.hist ∨ l.hist+l.bins*8 ≤ l.src+i*8)).trans
      ((pre.mem.frame _ (by omega)).symm.trans (pre.mem.keys i hi))
  · intro i hi
    change i < l.bins at hi
    have cell := inv.2.2.2.2.2.2 i hi
    have := l.endH
    rw [S.read,Nat.mod_eq_of_lt (by omega : l.hist+i*8 < M),if_pos hi] at cell
    exact cell
  · intro i hi
    have := z.hist
    exact outside _ (by omega)

theorem stable (z : Scatter.Target l) (d : Nat → Nat) (xs : List Nat) (len : xs.length = z.len)
    (u : S) (post : Stored z d xs (initialBuf z d xs) u) :
    Scatter.Final z d xs [] xs (initialBuf z d xs) u := by
  have cap := z.bound
  have pre : Scatter.Prefix d xs [] xs [] (initialBuf z d xs) := by
    simpa [initialBuf] using Scatter.initial d xs [] (fun i => l.original.get (z.dst+i*8))
  obtain ⟨safe,cur⟩ := Scatter.positions _ _ _ _ _ _ pre.split (by omega) pre.cur
  rw [len] at safe
  obtain ⟨out,h⟩ := post
  rw [scatter_eq _ _ _ _ (by omega) safe] at out
  exact ⟨Scatter.stable_slots _ _ _ _ _ _ _ _ len pre out,out,fun i hi => (h i hi).trans (cur i)⟩

theorem result (p : Program) (r : Route) (v : r.Valid p)
    (z : Scatter.Target l) (m : Word) (xs : List Nat)
    (s : S) (k : Nat) (pre : Entry r z m xs s k) :
    let d := digit r.store.stage m
    ∃ t, steps p (r.cost k l.bins l.len) s = some t ∧ t.pc = r.endPC l.len ∧
      t.trap = false ∧ High s t ∧ Scatter.Final z d xs [] xs (initialBuf z d xs) t := by
  obtain ⟨q,h,pc,live,high,small,view⟩ := histogram p r v z m xs s k pre
  have valid := v
  obtain ⟨_,_,_,_,_,_,disp,a,b,c,fr,ft,jump,test,join,_,_,stage⟩ := v
  have cap := l.bound
  have sz := pre.data.size
  have len := sz.trans pre.same.symm
  by_cases short : l.len < r.store.n
  · have src := pre.regs.src
    rw [stage] at src
    have base := (high _ (by unfold srcReg;omega : 18 ≤ srcReg r.store.stage)).trans src
    obtain ⟨u,path,loc,ok,ram,save,off,ptr,ten⟩ := skip p r valid r.short ⟨jump,test,join⟩
      q pc live l.len ((high _ (by unfold lenReg;split <;> decide)).trans pre.pred)
      (by omega) pre.nonzero short (by rw [base];omega)
    have regs : High s u := fun i hi => (save i (by omega)).trans (high i hi)
    have tn := c.2.2.1
    have st := c.2.1
    have pos := pre.nonzero
    let d := digit r.store.stage m
    let buf := initialBuf z d xs
    have input : Input r.tail l m xs :=
      ⟨sz,pre.data.words,by rw [← st,← stage];exact pre.data.fits⟩
    have cur : Scatter.Cursor r.tail z m u := by
      refine ⟨by rw [if_neg (by omega)];exact loc,ok,(regs _ (by decide)).trans pre.regs.hist,
        (regs _ (by decide)).trans pre.regs.mask,fun e => (regs _ (by decide)).trans (pre.masks.2.2 e),
        ?_,fun _ => ⟨off,ptr.trans base⟩,fun e => False.elim (by omega),fun e => False.elim (by omega)⟩
      rw [← st,regs _ (by unfold Scatter.dest;omega)];exact pre.dst
    have bnd : Bounded r.tail u := by
      intro i hi
      simp [scratch,tn] at hi
      by_cases eq : i = 10
      · subst i;exact ten
      rw [save i (by omega)];exact small i (by omega) hi.2
    have mem : Scatter.Memory z xs buf u := by
      obtain ⟨x,y⟩ := view
      exact ⟨by rw [ram];exact x,by rw [ram];exact y⟩
    have all : Scatter.Prefix d xs [] xs [] buf := by
      simpa [buf,initialBuf] using Scatter.initial d xs [] (fun i => l.original.get (z.dst+i*8))
    have safe := (Scatter.positions _ _ _ _ _ _ all.split (by omega) all.cur).1
    rw [len] at safe
    obtain ⟨t,trace,back,good,hist,out,hg,_⟩ := Scatter.loop p _ b ft z m xs buf u input cur mem
      (by rw [← st];exact safe) bnd l.len (by simp [tn])
    rw [← st] at hist out
    have steps' := (trace.enough _ (Nat.lt_succ_self _)).1
    refine ⟨t,?_,by simpa [Route.endPC,Nat.mod_eq_of_lt short,show l.len ≠ 0 by omega] using back,
      good,fun i hi => (hg i (Or.inl hi)).trans (regs i hi),stable z d xs len t ⟨out,hist⟩⟩
    rw [Route.cost,if_pos short,steps_add,h,Option.some_bind,steps_add,path];exact steps'
  have large := Nat.le_of_not_lt short
  obtain ⟨u,path,loc,ok,keep,ready⟩ := run_dispatch p _ _ disp q pc live l.len
    ((high 22 (by decide)).trans pre.len)
    ((high _ (by unfold lenReg;split <;> decide)).trans pre.pred) (by omega) large
  have saved : High s u := fun i hi => (keep.2 i (by omega)).trans (high i hi)
  have src := pre.regs.src
  rw [stage] at src
  rw [high _ (by unfold srcReg;omega),src] at ready
  let n := r.store.n
  let frontLen := l.len-l.len%n
  have width := disp.1
  have div : frontLen = n*(l.len/n) := by
    unfold frontLen n;rcases width with e|e <;> rw [e] <;> omega
  have pos : 0 < frontLen := by
    unfold frontLen n;rcases width with e|e <;> rw [e] at large ⊢ <;> omega
  have take : (xs.take frontLen).length = frontLen := by simp [sz,frontLen,Nat.min_eq_left (Nat.sub_le _ _)]
  have drop : (xs.drop frontLen).length = l.len%n := by
    simp [sz,frontLen]; have := Nat.mod_lt l.len (show 0 < n by unfold n;omega);omega
  have cut := List.take_append_drop frontLen xs
  let d := digit r.store.stage m
  let buf := initialBuf z d xs
  have mem : Scatter.Memory z xs buf u := by
    obtain ⟨x,y⟩ := view
    refine ⟨?_,?_⟩
    · rw [keep.1];exact x
    · rw [keep.1];exact y
  have partialPrefix : Scatter.Prefix d xs [] (xs.take frontLen) (xs.drop frontLen) buf := by
    simpa [buf,initialBuf] using Scatter.initial d (xs.take frontLen) (xs.drop frontLen)
      (fun i => l.original.get (z.dst+i*8))
  have mid (i : Nat) : ((xs.take frontLen).foldl (update true d) buf).1 i < M := by
    have cur := (Scatter.positions _ _ _ _ _ _ partialPrefix.split (by omega) partialPrefix.cur).2 i
    have room := Scatter.room d xs i
    rw [cur,List.nil_append]
    rw [Radix.count_eq,Radix.group] at room ⊢
    have le : ((xs.take frontLen).filter (fun x => d x == i)).length ≤
        (xs.filter (fun x => d x == i)).length := by
      conv => rhs; rw [← cut,List.filter_append,List.length_append]
      omega
    omega
  have all : Scatter.Prefix d xs [] xs [] buf := by
    simpa [buf,initialBuf] using Scatter.initial d xs [] (fun i => l.original.get (z.dst+i*8))
  have safe := (Scatter.positions _ _ _ _ _ _ all.split (by omega) all.cur).1
  rw [len] at safe
  have entry : Batch r.store l m u frontLen (l.len%n) :=
    ⟨loc,ok,⟨(saved _ (by unfold srcReg;omega)).trans src,
      (saved 21 (by decide)).trans pre.regs.hist,
      (saved 23 (by decide)).trans pre.regs.mask,
      fun e => (saved 26 (by decide)).trans (pre.masks.2.1 e)⟩,ready,
      fun i hi hj => by rw [keep.2 i hi];exact small i (by omega) hj⟩
  obtain ⟨t,last,back,good,g,out⟩ := store_run p _ _ _ a b c fr ft z m
    (xs.take frontLen) (xs.drop frontLen) (l.len/n) (take.trans div) (by rw [take];exact pos)
    u (by rw [cut];exact ⟨sz,pre.data.words,by rw [← stage];exact pre.data.fits⟩)
    (by rw [take,drop];exact entry) ((saved _ (by unfold Scatter.dest;omega)).trans pre.dst)
    (fun e => (saved 26 (by decide)).trans (pre.masks.2.2 e)) buf
    (by rw [cut];exact mem) mid (by rw [cut];exact safe)
  rw [cut] at out
  rw [drop] at last back
  exact ⟨t,by rw [Route.cost,if_neg short,steps_add,h,Option.some_bind,steps_add,path];exact last,
    back,good,fun i hi => (g i hi).trans (saved i hi),stable z d xs len t out⟩
end A64.ISA.Pass
