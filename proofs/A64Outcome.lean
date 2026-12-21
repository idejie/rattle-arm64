import A64Failure
namespace A64.ISA
open A64.Data Radix Pass

/-- Only allocations that actually succeed need storage. No histogram
    address is required after a failed temporary allocation. -/
structure CallABI (img : Image) (s : S) (e : Env) extends EntryABI img s where
  tmpWord : 2 ≤ s.get 1 → e.tmp < M
  success : 2 ≤ s.get 1 → e.tmp ≠ 0 → e.hist ≠ 0 →
    let n := numBins (input (project s))
    let l : Data.Layout := ⟨s.get 0,e.tmp,e.hist,s.get 1,n⟩
    l.Valid ∧ separation l s.sp ∧ e.tmp+s.get 1*8 < M ∧ e.hist+n*8 < M

def failureCost (b : Body) (fault : Piece) (e : Env) (xs : List Nat) :=
  let boot := b.loops.boot
  (b.route.first.length+1+b.init.cost xs.length+maskCost b.loops.mask xs.length) +
    (if e.tmp = 0 then boot.tmp.cost+(fault.body.length+1)
     else boot.tmp.cost+(boot.choose.body.length+1)+
       ((boot.pick (dense xs)).alloc.cost+(fault.body.length+1)))

def failedLog (e : Env) (xs : List Nat) :=
  if e.tmp = 0 then [Call.malloc (xs.length*8)]
  else [.malloc (xs.length*8),.calloc 1 (numBins xs*8)]

theorem before_malloc (img : Image) (e : Env) (b : Body) (v : b.Valid img e)
    (s : S) (pre : EntryABI img s) (large : 2 ≤ s.get 1) :
    let xs := input (project s)
    ∃ u, steps (program img e) (b.route.first.length+1+b.init.cost xs.length+
        maskCost b.loops.mask xs.length) s = some u ∧
      u.pc = b.loops.mask.tail.next ∧ u.trap = false ∧ Mask.acc u = measure xs ∧
      u.get 22 = xs.length ∧ u.sp = (gate s).sp ∧ u.ram = (gate s).ram ∧ u.calls = s.calls := by
  let xs := input (project s)
  have len := input_length s
  obtain ⟨t,path,h,entry⟩ := entry_path _ _ _ v s pre xs len large
  have cap := pre.bound
  have span : Mask.Span t (t.get 19) xs := by
    rw [h.addr]
    refine ⟨by rw [show xs.length = _ from len];exact cap,?_⟩
    intro i hi
    have hi' : i < s.get 1 := by rw [← len];exact hi
    have sep := pre.stack
    have space := pre.space
    unfold apart at sep
    have saved := stack_only s (s.sp-80) (by omega) pre.cap (s.get 0+i*8) (by omega) (by omega)
    have pop_ram (a : S) : (pop a).ram = a.ram := by rfl
    rw [Mask.cells,← input_cells s i hi',← saved,S.read,S.read,h.ram,pop_ram]
  obtain ⟨u,run,pc,live,f,acc⟩ := reduce_span _ _ v.2.2.2.1.1 xs t entry span h.live h.size
    (by unfold xs;omega)
  exact ⟨u,by rw [steps_add,path];exact run,pc,live,acc,
    (f.2.2.2 22 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.size,
    f.2.1.trans h.ctrl.sp,f.1.trans h.ram,f.2.2.1.trans (h.ctrl.callsEq.trans (gate_calls s))⟩

theorem failed_run (img : Image) (e : Env) (b : Body) (v : b.Valid img e)
    (fault : Piece) (cert : Faults (program img e) b.loops.boot fault)
    (s : S) (pre : CallABI img s e) (large : 2 ≤ s.get 1) (bad : e.tmp = 0 ∨ e.hist = 0) :
    let xs := input (project s)
    ∃ t, steps (program img e) (failureCost b fault e xs) s = some t ∧
      Halt fault (gate s) t ((failedLog e xs).reverse ++ s.calls) := by
  let xs := input (project s)
  obtain ⟨u,path,pc,ok,acc,n,stack,mem,log⟩ := before_malloc img e b v s pre.toEntryABI large
  have boot := v.2.2.2.1.2.1
  obtain ⟨start,tmp,_,_,_,sparse,full,missing,absent,diff⟩ := v.2.2.2.1.2.1
  obtain ⟨trap,tm,sp,de⟩ := cert
  have cap := pre.bound
  have len := input_length s
  by_cases null : e.tmp = 0
  · unfold CallSite.Valid Piece.Valid at tmp
    simp only [block_ext (program img ⟨0,0,fun _ => 0⟩) (program img e) rfl] at tmp
    obtain ⟨t,run,h⟩ := malloc_null img e _ u tmp missing (pc.trans start) ok
      (by omega) (by omega) null fault trap tm
    refine ⟨t,?_,h.pc,h.trap,h.sp.trans stack,h.ram.trans mem,?_⟩
    · simp only [failureCost,if_pos null,steps_add (program img e) (_+maskCost _ _) _ s,path,Option.some_bind]
      exact run
    · rw [h.calls,n,log,failedLog,if_pos null];rfl
  obtain ⟨q,select,loc,chosen⟩ := choose_run img e _ _ _ _ boot xs u pc ok acc n
    (by unfold xs;omega) (by unfold xs;omega) (Nat.pos_of_ne_zero null) (pre.tmpWord large)
  have alloc : (b.loops.boot.pick (dense xs)).alloc.Valid (program img e)
      (histOps (dense xs)) img.calloc := by
    have a := sparse.1
    have d := full.1
    unfold CallSite.Valid Piece.Valid at a d ⊢
    simp only [block_ext (program img ⟨0,0,fun _ => 0⟩) (program img e) rfl] at a d
    unfold Boot.pick;cases dense xs
    · exact a
    · exact d
  have target : (b.loops.boot.pick (dense xs)).alloc.fail = fault.pc := by
    unfold Boot.pick;split <;> assumption
  obtain ⟨t,run,h⟩ := calloc_null img e _ u q xs chosen alloc absent diff loc
    (bad.resolve_left null) fault trap target
  refine ⟨t,?_,h.pc,h.trap,h.sp.trans stack,h.ram.trans mem,?_⟩
  · rw [failureCost,if_neg null,steps_add,path,Option.some_bind,steps_add,select];exact run
  · rw [h.calls,allocations,log,failedLog,if_neg null];rfl

def outcomeCost (b : Body) (fault : Piece) (e : Env) (xs : List Nat) :=
  if 2 ≤ xs.length ∧ (e.tmp = 0 ∨ e.hist = 0) then failureCost b fault e xs else b.cost xs

/-- A trap is terminal. No unwind or release is implied by a BRK.
    The failed trace leaves memory exactly as it was after the spills. -/
def Matches (img : Image) (e : Env) (fault : Piece) (s t : S) (k : Kernel)
    (scratch : Nat → Buffer) : Outcome → Prop
  | .trap log =>
    Halt fault (gate s) t (log.reverse ++ s.calls) ∧ step (program img e) t = none ∧
    array t.read (s.get 0) (s.get 1) = input (project s)
  | .returned r =>
    t.trap = false ∧ t.pc = s.get 30 ∧ t.pc = r.pc ∧ t.sp = s.sp ∧ t.sp = r.cpu.sp ∧
    (∀ i, 19 ≤ i → i ≤ 29 → t.get i = s.get i ∧ t.get i = r.cpu.reg i) ∧
    t.calls = r.calls.reverse ++ s.calls ∧
    protocol (layout (project s) e.tmp e.hist (plan k (input (project s)))) .empty r.calls = true ∧
    array t.read (s.get 0) (s.get 1) = array r.cpu.mem (s.get 0) (s.get 1) ∧
    array t.read (s.get 0) (s.get 1) = runtimeSort (input (project s)) scratch

theorem outcome (img : Image) (e : Env) (b : Body) (v : b.Valid img e)
    (fault : Piece) (cert : Faults (program img e) b.loops.boot fault)
    (k : Kernel) (ok : k.Valid) (s : S) (pre : CallABI img s e) (scratch : Nat → Buffer) :
    ∃ t, steps (program img e) (outcomeCost b fault e (input (project s))) s = some t ∧
      Matches img e fault s t k scratch (executeSort k (project s) e.tmp e.hist e.volatile) := by
  have len := input_length s
  unfold outcomeCost
  split
  next bad =>
    have large : 2 ≤ s.get 1 := by omega
    obtain ⟨t,path,h⟩ := failed_run img e b v fault cert s pre large bad.2
    have log : executeSort k (project s) e.tmp e.hist e.volatile =
        .trap (failedLog e (input (project s))) := by
      unfold executeSort
      rw [if_neg (show ¬ (project s).reg 1 < 2 from Nat.not_lt.mpr large)]
      simp only [failedLog,len,schedule_eq _ ok,project]
      by_cases null : e.tmp = 0
      · simp [null,input,array]
      simp [null,bad.2.resolve_left null,input,array]
    rw [log]
    refine ⟨t,path,h,by simp [step,h.trap],?_⟩
    unfold input project array
    apply congrArg List.ofFn
    funext i
    have cap := pre.bound
    have space := pre.space
    have sep := pre.stack
    unfold apart at sep
    have keep := stack_only s (s.sp-80) (by omega) pre.cap (s.get 0+i.val*8)
      (by omega) (by omega)
    have pop_ram (a : S) : (pop a).ram = a.ram := by rfl
    simp only [S.read,pop_ram] at keep
    rw [S.read,h.ram]; exact keep
  next good =>
    have normal : ABI img s e := ⟨pre.toEntryABI,fun large =>
      pre.success large (fun a => good ⟨by omega,.inl a⟩) (fun a => good ⟨by omega,.inr a⟩)⟩
    obtain ⟨t,r,path,ret,live,pc,sp,regs,calls,protocol,arr,result⟩ :=
      refinement _ _ _ v _ ok s normal scratch
    obtain ⟨u,run,_,back,stack,saved,_⟩ := machine _ _ _ v s normal scratch
    rw [path] at run
    cases run
    rw [ret]
    exact ⟨t,path,live,back,pc,stack,sp,fun i a b => ⟨saved i a b,regs i a b⟩,calls,protocol,arr,result⟩
end A64.ISA
