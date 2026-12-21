import A64Refinement

namespace A64.ISA
open A64.Data Radix

/-- The target may include alignment padding before BRK. -/
def BreakAt (p : Program) (b : Piece) := b.Valid p [] [.brk]

theorem break_run {p : Program} {b : Piece} (v : BreakAt p b) (s : S)
    (start : s.pc = b.pc) (live : s.trap = false) :
    steps p (b.body.length+1) s = some {s with pc := b.endPC, trap := true} :=
  Piece.exec v start live

namespace Pass

def Faults (p : Program) (b : Boot) (fault : Piece) :=
  BreakAt p fault ∧ b.tmp.fail = fault.pc ∧ b.sparse.alloc.fail = fault.pc ∧
    b.dense.alloc.fail = fault.pc

/-- A failed allocator returns zero to CBZ. The next block ends in BRK
    without any fallthrough to initialization or a free call. -/
theorem null_exit {p : Program} {site : CallSite} {ops : List Op} {stub : Nat}
    (v : site.Valid p ops stub) {fault : Piece} (code : BreakAt p fault)
    (target : site.fail = fault.pc) (s : S) (pc : s.pc = site.call.next)
    (live : s.trap = false) (null : s.get 0 = 0) :
    steps p (site.check.body.length+1+(fault.body.length+1)) s =
      some {s with pc := fault.endPC, trap := true} := by
  have h := Piece.exec v.2.2 (pc.trans v.2.1) live
  have edge : steps p (site.check.body.length+1) s = some (withPC s fault.pc) := by
    simp [S.get] at null
    simpa [applyOp,S.get,null,target,withPC] using h
  rw [steps_add,edge,Option.some_bind]
  exact break_run code _ rfl live

structure Halt (fault : Piece) (s t : S) (log : List Call) : Prop where
  pc : t.pc = fault.endPC
  trap : t.trap = true
  sp : t.sp = s.sp
  ram : t.ram = s.ram
  calls : t.calls = log

theorem malloc_null (img : Image) (e : Env) (site : CallSite) (s : S)
    (v : site.Valid (program img e) tmpOps img.malloc) (missing : fetch img img.malloc = none)
    (pc : s.pc = site.call.pc) (live : s.trap = false)
    (pos : 0 < s.get 22) (cap : s.get 22*8 < M) (null : e.tmp = 0)
    (fault : Piece) (code : BreakAt (program img e) fault) (target : site.fail = fault.pc) :
    ∃ t, steps (program img e) (site.cost+(fault.body.length+1)) s = some t ∧
      Halt fault s t (.malloc (s.get 22*8) :: s.calls) := by
  obtain ⟨u,path,loc,lr,ok,ram,sp,calls,regs⟩ := callCode _ _ _ _ v s pc live
  have good : u.trap = false := ok.trans live
  have no : instruction (program img e) img.malloc = none := by simp [instruction,program,missing]
  have len : u.get 0 = s.get 22*8 := by
    rw [regs _ (by decide)]
    simp [S.get] at cap pos
    simp [tmpOps,applyOp,S.get,S.base,S.put,Bank.retrieve,cmp,cond,Nat.mod_eq_of_lt cap,
      show 1 ≤ s.x.get 22*8 by omega,show s.x.get 22*8 ≠ 1 by omega]
  let w := Clobbered e u site.call.next 0 (.malloc (s.get 22*8))
  have call : step (program img e) u = some w := by
    simp only [step,good,Bool.false_eq_true,if_false,loc,no]
    simp [program,missing,invoke,lr,len,w,Clobbered,null]
  have last := null_exit v code target w rfl good (by simp [w,Clobbered,S.put,S.get,Bank.retrieve])
  refine ⟨{w with pc := fault.endPC,trap := true},?_,rfl,rfl,sp,ram,congrArg (List.cons (Call.malloc (s.get 22*8))) calls⟩
  rw [CallSite.cost,Nat.add_assoc _ (site.check.body.length+1),steps_add,steps_add,path,
    Option.some_bind,steps,call,Option.some_bind,steps,Option.some_bind]
  exact last

theorem calloc_null (img : Image) (e : Env) (site : CallSite) (s u : S) (xs : List Nat)
    (h : Chosen s u xs e) (v : site.Valid (program img e) (histOps (dense xs)) img.calloc)
    (missing : fetch img img.calloc = none) (diff : img.calloc ≠ img.malloc)
    (pc : u.pc = site.call.pc) (null : e.hist = 0)
    (fault : Piece) (code : BreakAt (program img e) fault) (target : site.fail = fault.pc) :
    ∃ t, steps (program img e) (site.cost+(fault.body.length+1)) u = some t ∧
      Halt fault s t (allocations xs s) := by
  obtain ⟨a,b,live,mem,_⟩ := hist_args _ _ _ _ h
  have hc := control_fold h.ctrl (histOps (dense xs)) (by cases dense xs <;> decide)
  obtain ⟨q,path,loc,lr,ok,ram,sp,calls,regs⟩ := callCode _ _ _ _ v u pc h.live
  have good := ok.trans live
  have no : instruction (program img e) img.calloc = none := by simp [instruction,program,missing]
  let w := Clobbered e q site.call.next 0 (.calloc 1 (numBins xs*8))
  have call : step (program img e) q = some w := by
    simp only [step,good,Bool.false_eq_true,if_false,loc,no]
    simp [program,missing,diff,invoke,lr,regs 0 (by decide),regs 1 (by decide),a,b,
      null,w,Clobbered]
  have last := null_exit v code target w rfl good (by simp [w,Clobbered,S.put,S.get,Bank.retrieve])
  refine ⟨{w with pc := fault.endPC,trap := true},?_,rfl,rfl,sp.trans hc.sp,ram.trans mem,
    congrArg (List.cons (Call.calloc 1 (numBins xs*8))) (calls.trans hc.callsEq)⟩
  rw [CallSite.cost,Nat.add_assoc _ (site.check.body.length+1),steps_add,steps_add,path,
    Option.some_bind,steps,call,Option.some_bind,steps,Option.some_bind]
  exact last
end Pass
end A64.ISA
