import A64Prologue
import A64Cleanup

namespace A64.ISA
open A64.Data Radix

structure Body where
  route : Route
  init : Prologue
  loops : Pass.Loops
  release : Cleanup
  tail : Tail

def Body.Valid (img : Image) (e : Env) (b : Body) :=
  b.route.entry = img.start ∧ b.route.Valid (program img e) ∧
  b.init.Valid (program img e) b.route b.loops.mask ∧ b.loops.Valid img e ∧
  b.release.Valid img b.tail ∧ b.tail.Valid img ∧
  ∀ xs, b.loops.exit xs = b.release.hist.pc ∨ b.loops.exit xs = b.release.jump.pc

def Body.cost (b : Body) (xs : List Nat) :=
  if xs.length < 2 then (b.route.first.length+1)+(b.route.last.length+1)
  else b.route.first.length+1+b.init.cost xs.length+b.loops.steps xs+
    b.release.cost b.tail (b.loops.exit xs)

/-- The loop cursor uses strict end bounds, even after the final load.
    Short inputs never allocate. -/
structure EntryABI (img : Image) (s : S) : Prop where
  pc : s.pc = img.start
  live : s.trap = false
  space : 80 ≤ s.sp
  cap : s.sp < M
  aligned : s.sp%16 = 0
  regs : ∀ i, s.get i < M
  keys : ∀ x ∈ input (project s), x < M
  size : s.get 1*8 < 2^63
  bound : s.get 0+s.get 1*8 < M
  stack : apart (s.sp-80) 10 (s.get 0) (s.get 1)

structure ABI (img : Image) (s : S) (e : Env) extends EntryABI img s where
  fresh : 2 ≤ s.get 1 →
    let n := Pass.numBins (input (project s))
    let l : Data.Layout := ⟨s.get 0,e.tmp,e.hist,s.get 1,n⟩
    l.Valid ∧ separation l s.sp ∧ e.tmp+s.get 1*8 < M ∧ e.hist+n*8 < M

def history (e : Env) (xs : List Nat) :=
  if xs.length < 2 then [] else
    Call.malloc (xs.length*8) :: .calloc 1 (Pass.numBins xs*8) ::
      (Pass.resets e.hist (Pass.numBins xs) (if dense xs then 1 else 5) ++
       [.free e.hist,.free e.tmp])

theorem input_length (s : S) : (input (project s)).length = s.get 1 := by
  simp [input,project,array]

theorem input_cells (s : S) (i : Nat) (hi : i < s.get 1) :
    s.read (s.get 0+i*8) = source (input (project s)) i := by
  simp [source,input,project,array,List.getElem?_eq_getElem,hi]

theorem stack_disjoint (sp ptr n : Nat) (room : 80 ≤ sp)
    (sep : apart (sp-80) 10 ptr n) (a : Nat) (lo : sp-80 ≤ a) (hi : a < sp) :
    a < ptr ∨ ptr+n*8 ≤ a := by unfold apart at sep;omega

theorem entry_path (img : Image) (e : Env) (b : Body) (v : b.Valid img e)
    (s : S) (pre : EntryABI img s) (xs : List Nat) (len : xs.length = s.get 1)
    (large : 2 ≤ s.get 1) :
    ∃ t, steps (program img e) (b.route.first.length+1+b.init.cost xs.length) s = some t ∧
      Initialized (gate s) t (s.get 0) xs.length ∧ Pass.MaskEntry b.loops.mask xs t := by
  have path := entry_sim _ _ v.2.1 s (pre.pc.trans v.1.symm) pre.live
  rw [if_pos large] at path
  let a := withPC (gate s) b.route.target
  have same (i : Nat) : a.get i = s.get i := by simp only [a,withPC,S.get,gate_x]
  obtain ⟨t,next,init,start⟩ := prologue _ _ _ _ v.2.2.1 a rfl ((gate_live s).trans pre.live)
    xs ((same 1).trans len.symm) (by rw [len];exact pre.regs 1) (by rw [same];exact pre.regs 0)
  refine ⟨t,by rw [steps_add,path];exact next,⟨init.addr.trans (same 0),init.size,
    init.live,init.ram,⟨init.ctrl.sp,init.ctrl.callsEq,init.ctrl.keep⟩⟩,start⟩

theorem make_input (img : Image) (e : Env) (s t : S) (pre : ABI img s e)
    (xs : List Nat) (eq : xs = input (project s)) (large : 2 ≤ s.get 1)
    (init : Initialized (gate s) t (s.get 0) xs.length) :
    ∃ (l : Count.Layout) (z : Scatter.Target l), l.src = s.get 0 ∧
      l.original = (gate s).ram ∧ Pass.InputState z e xs t ∧
      ∀ a, s.sp-80 ≤ a → a < s.sp → Pass.Protected z a := by
  subst xs
  have len := input_length s
  obtain ⟨⟨src,tmp,hist,st,hs,ht⟩,⟨a,b,c⟩,bt,bh⟩ := pre.fresh large
  let l : Count.Layout := ⟨s.get 0,e.hist,s.get 1,Pass.numBins (input (project s)),(gate s).ram,
    pre.bound,bh,Or.symm hs⟩
  let z : Scatter.Target l := ⟨e.tmp,s.get 1,⟨tmp.2.1,src.2.1,hist.2.1⟩,bt,st,ht⟩
  refine ⟨l,z,rfl,rfl,⟨by exact Nat.lt_of_lt_of_le (by decide : 0 < 2) large,
    len,rfl,rfl,rfl,rfl,⟨Nat.pos_of_ne_zero tmp.1,Nat.pos_of_ne_zero hist.1⟩,
    pre.keys,init.ram,?_,init.addr,init.size.trans len,init.live⟩,?_⟩
  · intro i hi
    change i < s.get 1 at hi
    have sep := pre.stack
    have bound := pre.bound
    have space := pre.space
    unfold apart at sep
    have cap : s.get 0+i*8 < M := by omega
    have outside := stack_only s (s.sp-80) (by omega) pre.cap _ cap (by omega)
    have pop_ram (u : S) : (pop u).ram = u.ram := by rfl
    rw [← input_cells s i hi,← outside,init.ram,S.read,Nat.mod_eq_of_lt cap,pop_ram]
  · intro x lo hi
    exact ⟨⟨stack_disjoint _ _ _ pre.space c x lo hi,stack_disjoint _ _ _ pre.space b x lo hi⟩,
      stack_disjoint _ _ _ pre.space a x lo hi⟩

theorem machine (img : Image) (e : Env) (b : Body) (valid : b.Valid img e)
    (s : S) (pre : ABI img s e) (scratch : Nat → Buffer) :
    let xs := input (project s)
    ∃ r, steps (program img e) (b.cost xs) s = some r ∧
      r.trap = false ∧ r.pc = s.get 30 ∧ r.sp = s.sp ∧
      (∀ i, 19 ≤ i → i ≤ 29 → r.get i = s.get i) ∧
      r.calls = (history e xs).reverse ++ s.calls ∧
      array r.read (s.get 0) (s.get 1) = runtimeSort xs scratch := by
  let xs := input (project s)
  have len : xs.length = s.get 1 := input_length s
  by_cases short : xs.length < 2
  · obtain ⟨r,path,ok,pc,sp,regs,log,arr⟩ := short_return _ b.route valid.2.1 s
      (pre.pc.trans valid.1.symm) pre.live (by omega) pre.space pre.cap pre.regs
      (Nat.le_of_lt pre.bound) pre.stack scratch
    exact ⟨r,by rw [Body.cost,if_pos short];exact path,ok,pc,sp,fun i _ _ => regs i,
      by rw [history,if_pos short];exact log,arr⟩
  have large : 2 ≤ s.get 1 := by omega
  obtain ⟨t,start,init,seed⟩ := entry_path _ _ _ valid s pre.toEntryABI xs len large
  obtain ⟨l,z,src,orig,state,protect⟩ := make_input _ _ _ _ pre xs rfl large init
  obtain ⟨_,_,_,loops,clean,tail,exit⟩ := valid
  obtain ⟨u,run,pc,ok,tmp,hist,ctrl,frame,arr⟩ :=
    Pass.loops_frame img e _ loops z xs t state seed (by omega) scratch
  have saved : SavedFrame s u :=
    ⟨ctrl.sp.trans init.ctrl.sp,fun j a b =>
      (ctrl.keep j a b).trans ((init.ctrl.keep j a b).trans (by simp [S.get,gate_x])),
      fun x lo hi => by rw [frame _ (protect x lo hi),orig]⟩
  have bound := z.bound
  have cap := l.endH
  obtain ⟨r,last,back,sp,ram,live,log,regs⟩ := cleanup_run _ e _ tail _ clean s u saved
    pre.space pre.cap pre.regs (by rw [pc];exact exit xs) ok (by omega) (by omega)
  rw [pc] at last
  refine ⟨r,?_,live,back,sp,regs,?_,?_⟩
  · rw [Body.cost,if_neg short,steps_add,steps_add,start,Option.some_bind,run];exact last
  · have count : (b.loops.rest xs).length = if dense xs then 1 else 5 := by
      unfold Pass.Loops.rest;split
      · exact loops.2.2.2.2.2
      · exact loops.2.2.2.1
    rw [log,tmp,hist,ctrl.callsEq,Pass.allocations,init.ctrl.callsEq,gate_calls,count,
      ← state.bins,← state.heap,← state.tmp,history,if_neg short]
    simp [Pass.resets,List.append_assoc,xs]
  · have same : r.read = u.read := by funext a;rw [S.read,S.read,ram]
    rw [same,← src,← len,state.len];exact arr

end A64.ISA
