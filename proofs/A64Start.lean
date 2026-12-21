import A64Boot
namespace A64.ISA.Pass
open A64.Data Radix Count

variable {l : Count.Layout}

structure InputState (z : Scatter.Target l) (e : Env) (xs : List Nat) (s : S) : Prop where
  pos : 0 < l.len
  len : xs.length = l.len
  dst : z.len = l.len
  bins : numBins xs = l.bins
  tmp : e.tmp = z.dst
  heap : e.hist = l.hist
  nonnull : 0 < e.tmp ∧ 0 < e.hist
  words : ∀ x ∈ xs, x < M
  ram : s.ram = l.original
  keys : ∀ i, i < l.len → s.ram.get (l.src+i*8) = source xs i
  base : s.get 19 = l.src
  size : s.get 22 = l.len
  live : s.trap = false

structure Fixed (z : Scatter.Target l) (xs : List Nat) (t : S) : Prop where
  live : t.trap = false
  src : t.get 19 = l.src
  dst : t.get 20 = z.dst
  hist : t.get 21 = l.hist
  len : t.get 22 = l.len
  full : t.get 23 = (active xs).toNat
  low : dense xs = true → t.get 26 = (active xs).toNat%2^32
  dyn : dense xs = true → t.get 25+8 = l.bins*8
  pred : t.get (if dense xs then 24 else 23) = l.len-1
  zero : t.get 10 = 0
  small : ∀ i, 11 ≤ i → i ≤ 17 → t.get i < M
  view : View l (source xs) (fun _ => 0) t.ram

theorem fix (z : Scatter.Target l) (xs : List Nat) (s : S)
    (pos : 0 < l.len) (len : xs.length = l.len) (live : s.trap = false)
    (src : s.get 19 = l.src) (dst : s.get 20 = z.dst) (hist : s.get 0 = l.hist)
    (n : s.get 22 = l.len) (m : s.get 23 = (unionMask xs).toNat)
    (low : s.get 26 = (unionMask xs).toNat%2^32) (dyn : dense xs = true → s.get 25+8 = l.bins*8)
    (small : ∀ i, 10 ≤ i → i < 18 → s.get i < M)
    (view : View l (source xs) (fun _ => 0) s.ram) :
    Fixed z xs ((fixOps (dense xs)).foldl applyOp s) := by
  have cap := l.bound
  have endH := l.endH
  have diff : minus l.len 1 % M = l.len-1 := by unfold minus M at *;omega
  simp [S.get] at src dst hist n m low dyn small
  cases mode : dense xs <;> constructor
  all_goals
    simp [fixOps,applyOp,S.base,S.get,S.ptr,S.put,Bank.retrieve,live,src,dst,hist,n,m,
      low,mode,dyn,diff,active,len,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : l.hist < M),
      Nat.mod_eq_of_lt (by unfold M at *;omega : l.len-1 < 2^64)]
  all_goals try exact view
  all_goals
    intro i a b
    simpa [show 10 ≠ i by omega,show 21 ≠ i by omega,show 23 ≠ i by omega,show 24 ≠ i by omega]
      using small i (by omega) (by omega)

def allocations (xs : List Nat) (s : S) :=
  Call.calloc 1 (numBins xs*8) :: .malloc (xs.length*8) :: s.calls

theorem allocate (img : Image) (e : Env) (i : Init) (r : Route)
    (z : Scatter.Target l) (xs : List Nat) (s u : S) (pre : InputState z e xs s)
    (v : i.Valid (program img e) r (dense xs) img.calloc)
    (missing : fetch img img.calloc = none) (diff : img.calloc ≠ img.malloc)
    (pc : u.pc = i.alloc.call.pc) (h : Chosen s u xs e) :
    ∃ w, steps (program img e) (i.alloc.cost+i.fixup.body.length) u = some w ∧
      w.pc = i.head.branch.pc ∧ Control s w (allocations xs s) ∧ Fixed z xs w := by
  obtain ⟨a,b,live,ram,base,dst,n,m,lo,dyn⟩ := hist_args _ _ _ _ h
  have cap := l.endH
  have size := pre.bins
  have bound : numBins xs ≤ 65536 := by
    unfold numBins;split;next hh => have := dense_cap xs hh;omega
    decide
  obtain ⟨t,path,back,ok,addr,keep,sp,calls,small,bins,frame⟩ :=
    calloc _ e _ u _ v.1 missing diff pc h.live _ pre.nonnull.2 (by rw [pre.heap,size];exact cap)
      bound live a b
  rw [pre.heap] at addr
  rw [pre.heap,size] at bins frame
  have out (a : Nat) (ha : a < l.hist ∨ l.hist+l.bins*8 ≤ a) :
      t.ram.get a = l.original.get a := by rw [frame a ha,ram,pre.ram]
  have view : View l (source xs) (fun _ => 0) t.ram := by
    refine ⟨?_,bins,fun _ _ => by decide,out⟩
    intro j hj
    have := l.sep
    rw [out _ (by omega),← pre.ram,pre.keys _ hj]
  have done := fix z xs t pre.pos pre.len ok
    ((keep 19 (by decide) (by decide)).trans (base.trans pre.base))
    ((keep 20 (by decide) (by decide)).trans (dst.trans pre.tmp)) addr
    ((keep 22 (by decide) (by decide)).trans (n.trans pre.len))
    ((keep 23 (by decide) (by decide)).trans m) ((keep 26 (by decide) (by decide)).trans lo)
    (by rw [keep 25 (by decide) (by decide),← size];exact dyn) small view
  have last := Piece.exec v.2.2.1 (back.trans v.2.1) ok
  have ctrl : Control s ((fixOps (dense xs)).foldl applyOp t) (allocations xs s) := by
    have hc := control_fold h.ctrl (histOps (dense xs)) (by cases dense xs <;> decide)
    apply control_fold _ _ (by cases dense xs <;> decide)
    exact ⟨sp.trans hc.sp,calls.trans (by rw [hc.callsEq];rfl),
      fun j a b => (keep j (by omega) (by omega)).trans (hc.keep j a b)⟩
  generalize (fixOps (dense xs)).foldl applyOp t = q at done last ctrl
  refine ⟨withPC q i.fixup.endPC,?_,v.2.2.2.1,⟨ctrl.sp,ctrl.callsEq,ctrl.keep⟩,?_⟩
  · rw [steps_add,path];exact last
  · exact ⟨done.live,done.src,done.dst,done.hist,done.len,done.full,done.low,done.dyn,
      done.pred,done.zero,done.small,done.view⟩
end A64.ISA.Pass
