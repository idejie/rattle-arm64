import A64Select
namespace A64.ISA.Pass
open A64.Data Radix

structure CallSite where
  call : Piece
  check : Piece
  fail : Nat

def CallSite.Valid (p : Program) (site : CallSite) (ops : List Op) (stub : Nat) :=
  site.call.Valid p ops [.branch stub true] ∧ site.call.next = site.check.pc ∧
  site.check.Valid p [] [.zero site.fail 0]

def CallSite.cost (site : CallSite) := site.call.body.length+1+1+(site.check.body.length+1)

def Clobbered (e : Env) (s : S) (pc ptr : Nat) (call : Data.Call) :=
  let regs := (List.range 18).foldl (fun b i => Bank.insert b i (e.volatile i % M)) s.x
  ({s with x := regs,pc,flags := {},calls := call::s.calls} : S).put 0 ptr

theorem callCode (p : Program) (site : CallSite) (ops : List Op) (stub : Nat)
    (v : site.Valid p ops stub) (s : S) (start : s.pc = site.call.pc)
    (live : s.trap = false) :
    let w := ops.foldl applyOp s
    ∃ u, steps p (site.call.body.length+1) s = some u ∧ u.pc = stub ∧
      u.get 30 = site.call.next ∧ u.trap = w.trap ∧ u.ram = w.ram ∧ u.sp = w.sp ∧ u.calls = w.calls ∧
      ∀ i, i ≠ 30 → u.get i = w.get i := by
  have path := Piece.exec v.1 start live
  generalize ops.foldl applyOp s = w at path ⊢
  refine ⟨_,path,?_⟩
  simp [applyOp,withPC,S.put,S.get,Bank.retrieve,Piece.next]
  intro i hi;simp [Ne.symm hi]

theorem checked (p : Program) (site : CallSite) (ops : List Op) (stub : Nat)
    (v : site.Valid p ops stub) (s : S) (pc : s.pc = site.call.next)
    (live : s.trap = false) (nz : s.get 0 ≠ 0) :
    steps p (site.check.body.length+1) s = some (withPC s site.check.next) := by
  have path := Piece.exec v.2.2 (pc.trans v.2.1) live
  simp [S.get] at nz
  simpa [withPC,Piece.next,applyOp,S.get,nz] using path

theorem saved (e : Env) (s : S) (pc ptr : Nat) (call : Data.Call) :
    SafeRegs s (Clobbered e s pc ptr call) ∧
      ∀ i, 10 ≤ i → i < 18 → (Clobbered e s pc ptr call).get i < M := by
  constructor
  · intro i lo hi
    simp [Clobbered,S.put,S.get,show i ≠ 31 by omega,Bank.retrieve,show 0 ≠ i by omega]
    exact clobber e s.x _ i (by intro j hj;simp at hj;omega)
  · intro i lo hi
    simp [Clobbered,S.put,S.get,show i ≠ 31 by omega,Bank.retrieve,show 0 ≠ i by omega]
    exact volatile_small e s.x _ i (by simp;omega)

def tmpOps : List Op := [.left 8 22 3,.sub 31 8 1 true true,.select 0 8 31 8 true]

theorem malloc (img : Image) (e : Env) (site : CallSite) (s : S)
    (v : site.Valid (program img e) tmpOps img.malloc) (missing : fetch img img.malloc = none)
    (pc : s.pc = site.call.pc) (live : s.trap = false)
    (pos : 0 < s.get 22) (cap : s.get 22*8 < M) (base : 0 < e.tmp) (small : e.tmp < M) :
    ∃ t, steps (program img e) site.cost s = some t ∧ t.pc = site.check.next ∧
      t.trap = false ∧ t.ram = s.ram ∧ SafeRegs s t ∧ t.sp = s.sp ∧
      t.calls = .malloc (s.get 22*8) :: s.calls ∧ t.get 0 = e.tmp := by
  obtain ⟨u,path,loc,lr,ok,ram,sp,calls,regs⟩ := callCode _ _ _ _ v s pc live
  have keep : SafeRegs s u := by
    intro i lo hi
    rw [regs _ (by omega)]
    simp [tmpOps,applyOp,S.put,S.get,Bank.retrieve,show 0 ≠ i by omega,show 8 ≠ i by omega]
  have good : u.trap = false := ok.trans live
  have no : instruction (program img e) img.malloc = none := by simp [instruction,program,missing]
  have len : u.get 0 = s.get 22*8 := by
    rw [regs _ (by decide)]
    simp [S.get] at cap pos
    simp [tmpOps,applyOp,S.get,S.base,S.put,Bank.retrieve,cmp,cond,Nat.mod_eq_of_lt cap,
      show 1 ≤ s.x.get 22*8 by omega,show s.x.get 22*8 ≠ 1 by omega]
  let w := Clobbered e u site.call.next e.tmp (.malloc (s.get 22*8))
  have call : step (program img e) u = some w := by
    simp only [step,good,Bool.false_eq_true,if_false,loc,no]
    simp [program,missing,invoke,lr,len,w,Clobbered]
  have out : w.get 0 = e.tmp := by simp [w,Clobbered,S.put,S.get,Bank.retrieve,Nat.mod_eq_of_lt small]
  have exit := checked _ _ _ _ v w rfl good (by omega)
  refine ⟨withPC w site.check.next,?_,rfl,good,ram,fun i lo hi =>
    ((saved e u _ _ _).1 i lo hi).trans (keep i lo hi),sp,
    congrArg (List.cons (Call.malloc (s.get 22*8))) calls,out⟩
  rw [CallSite.cost,steps_add,steps_add,path,Option.some_bind,steps,call];exact exit

theorem calloc (img : Image) (e : Env) (site : CallSite) (s : S) (ops : List Op)
    (v : site.Valid (program img e) ops img.calloc) (missing : fetch img img.calloc = none)
    (diff : img.calloc ≠ img.malloc) (pc : s.pc = site.call.pc) (live : s.trap = false)
    (bins : Nat) (pos : 0 < e.hist) (cap : e.hist+bins*8 < M) (limit : bins ≤ 65536)
    (good : (ops.foldl applyOp s).trap = false) (a : (ops.foldl applyOp s).get 0 = 1)
    (b : (ops.foldl applyOp s).get 1 = bins*8) :
    ∃ t, steps (program img e) site.cost s = some t ∧ t.pc = site.check.next ∧
      t.trap = false ∧ t.get 0 = e.hist ∧ SafeRegs (ops.foldl applyOp s) t ∧
      t.sp = (ops.foldl applyOp s).sp ∧
      t.calls = .calloc 1 (bins*8) :: (ops.foldl applyOp s).calls ∧
      (∀ i, 10 ≤ i → i < 18 → t.get i < M) ∧
      (∀ i, i < bins → t.ram.get (e.hist+i*8) = 0) ∧ Outside e.hist bins (ops.foldl applyOp s) t := by
  obtain ⟨u,path,loc,lr,ok,ram,sp,calls,regs⟩ := callCode _ _ _ _ v s pc live
  have ready := ok.trans good
  have no : instruction (program img e) img.calloc = none := by simp [instruction,program,missing]
  let w := Clobbered e u site.call.next e.hist (.calloc 1 (bins*8))
  have call : step (program img e) u = some (cleared w e.hist bins) := by
    simp only [step,ready,Bool.false_eq_true,if_false,loc,no]
    simp [program,missing,diff,invoke,lr,regs 0 (by decide),regs 1 (by decide),a,b,
      show e.hist ≠ 0 by omega,zero,guard,show bins*8 ≤ 65536*8 by omega,
      show e.hist+bins*8 ≤ M by omega,w,Clobbered,cleared]
  obtain ⟨inside,out,ret,tr,bank,spw,cw⟩ := clear_cells w e.hist bins cap
  have same : (cleared w e.hist bins).get = w.get := by funext i;simp [S.get,bank]
  have value : (cleared w e.hist bins).get 0 = e.hist := by
    rw [same];simp [w,Clobbered,S.put,S.get,Bank.retrieve,Nat.mod_eq_of_lt (by omega : e.hist < M)]
  have exit := checked _ _ _ _ v _ ret (tr.trans ready) (by omega : (cleared w e.hist bins).get 0 ≠ 0)
  refine ⟨withPC (cleared w e.hist bins) site.check.next,?_,rfl,tr.trans ready,value,?_,spw.trans sp,
    cw.trans (congrArg (List.cons (Call.calloc 1 (bins*8))) calls),?_,inside,
    fun i hi => (out i hi).trans (congrArg (fun bank : Bank => bank.get i) ram)⟩
  · rw [CallSite.cost,steps_add,steps_add,path,Option.some_bind,steps,call];exact exit
  · intro i lo hi
    change (cleared w e.hist bins).get i = _
    rw [same];exact ((saved e u _ _ _).1 i lo hi).trans (regs _ (by omega))
  · intro i lo hi
    change (cleared w e.hist bins).get i < _
    rw [same];exact (saved e u _ _ _).2 i lo hi
end A64.ISA.Pass
