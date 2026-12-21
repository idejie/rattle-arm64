import A64EdgeLoop
namespace A64.ISA.Mesh
open Closure Pass A64.Data

def allocOps : List Op :=
  [.logic 21 31 0 1,.logic 22 31 1 1,.plus 20 1 1 1,.left 8 20 3,
   .sub 31 8 1 true true,.select 0 8 31 8 true]

def bytes (n : Nat) := if n = 0 then 1 else n*24

theorem allocationArgs (s : S) (n : Nat) (count : s.get 1 = n)
    (ptr : s.get 0 < M) (cap : n*24 < M) :
    let t := allocOps.foldl applyOp s
    t.get 21 = s.get 0 ∧ t.get 22 = n ∧ t.get 20 = n*3 ∧ t.get 0 = bytes n := by
  simp [S.get] at ptr count
  have size : n+n*2 = n*3 := by omega
  by_cases z : n = 0
  · subst z
    simp [allocOps,applyOp,S.put,S.base,S.get,Bank.retrieve,count,
      Nat.mod_eq_of_lt ptr,cmp,cond,bytes]
  · have c : n*3*8 < M := by omega
    simp [allocOps,applyOp,S.put,S.base,S.get,Bank.retrieve,count,Nat.mod_eq_of_lt ptr,
      size,Nat.mod_eq_of_lt (show n < M by omega),Nat.mod_eq_of_lt (show n*3 < M by omega),
      Nat.mod_eq_of_lt c,cmp,cond,bytes,z,show 1 ≤ n*3*8 by omega,show n*3*8 ≠ 1 by omega]
    <;> omega

structure Reserved (s t : S) (n a : Nat) : Prop where
  live : t.trap = false
  sp : t.sp = s.sp
  ram : t.ram = s.ram
  calls : t.calls = .malloc (bytes n)::s.calls
  ptr : t.get 0 = a
  src : t.get 21 = s.get 0
  len : t.get 22 = n
  total : t.get 20 = n*3

set_option maxHeartbeats 800000 in
theorem reserve (img : Image) (e : Env) (site : CallSite) (s : S)
    (v : site.Valid (program img e) allocOps img.malloc) (missing : fetch img img.malloc = none)
    (pc : s.pc = site.call.pc) (live : s.trap = false)
    (n : Nat) (count : s.get 1 = n) (ptr : s.get 0 < M) (cap : n*24 < M) (small : e.tmp < M) :
    ∃ t, Runs (program img e) s t ∧ t.pc = site.call.next ∧ Reserved s t n e.tmp := by
  obtain ⟨u,path,loc,lr,ok,ram,sp,calls,regs⟩ := callCode _ _ _ _ v s pc live
  have good : u.trap = false := ok.trans live
  have no : instruction (program img e) img.malloc = none := by simp [instruction,program,missing]
  obtain ⟨src,len,total,amount⟩ := allocationArgs s n count ptr cap
  have size := (regs 0 (by decide)).trans amount
  let w := Clobbered e u site.call.next e.tmp (.malloc (bytes n))
  have call : step (program img e) u = some w := by
    simp only [step,good,Bool.false_eq_true,if_false,loc,no]
    simp [program,missing,invoke,lr,size,w,Clobbered]
  have safe : SafeRegs u w := (Pass.saved e u site.call.next e.tmp (.malloc (bytes n))).1
  refine ⟨w,Runs.thenRun (t := u) ⟨_,path⟩ ⟨1,by rw [steps,call];rfl⟩,rfl,
    good,sp,ram,congrArg (List.cons (Call.malloc (bytes n))) calls,?_,?_,?_,?_⟩
  · simp [w,Clobbered,S.put,S.get,Bank.retrieve,Nat.mod_eq_of_lt small]
  · exact (safe 21 (by decide) (by decide)).trans ((regs 21 (by decide)).trans src)
  · exact (safe 22 (by decide) (by decide)).trans ((regs 22 (by decide)).trans len)
  · exact (safe 20 (by decide) (by decide)).trans ((regs 20 (by decide)).trans total)

def saveBuffer : List Op := [.logic 19 31 0 1]
def initEdges : List Op :=
  [.logic 8 31 22 1,.literal 12 0,.addImm 9 19 8,.logic 10 31 21 1]
def sortArgs (empty : Bool) : List Op :=
  [if empty then .literal 20 0 else .addImm 20 11 3,.logic 0 31 19 1,.logic 1 31 20 1]

theorem save_step (b : Piece) (empty : Nat) (s : S) (a n : Nat)
    (base : s.get 0 = a) (len : s.get 22 = n) (cap : a < M) :
    let t := after b saveBuffer (.zero empty 22) s
    t.pc = (if n = 0 then empty else b.next) ∧ t.get 19 = a ∧ t.get 20 = s.get 20 ∧
    t.get 21 = s.get 21 ∧ t.get 22 = n := by
  simp [S.get] at base len
  simp [zero_pc,saveBuffer,applyOp,withPC,S.get,S.put,Bank.retrieve,base,len,Nat.mod_eq_of_lt cap]

theorem init_step (b : Piece) (s : S) (a n src : Nat) (base : s.get 19 = a)
    (len : s.get 22 = n) (ptr : s.get 21 = src) (cap : a+8 < M) (small : src < M)
    (lim : n < M) :
    let t := withPC (initEdges.foldl applyOp s) b.endPC
    t.get 19 = a ∧ t.get 20 = s.get 20 ∧ t.get 8 = n ∧ t.get 9 = a+8 ∧
    t.get 10 = src ∧ t.get 12 = 0 := by
  simp [S.get] at base len ptr
  simp [initEdges,applyOp,withPC,S.get,S.put,S.base,S.ptr,Bank.retrieve,base,len,ptr,
    Nat.mod_eq_of_lt cap,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt lim]

theorem sort_step (b : Piece) (s : S) (empty : Bool) (dst a n : Nat)
    (base : s.get 19 = a) (cap : a < M) (lim : n*3 < M)
    (size : if empty then n = 0 else s.get 11+3 = n*3) :
    let t := after b (sortArgs empty) (.branch dst true) s
    t.pc = dst ∧ t.get 0 = a ∧ t.get 1 = n*3 ∧ t.get 19 = a ∧ t.get 20 = n*3 ∧
    t.get 30 = b.next ∧ t.sp = s.sp ∧ t.ram = s.ram ∧ t.calls = s.calls ∧ t.trap = s.trap := by
  simp [S.get] at base
  cases empty <;> simp [S.get] at size <;>
    simp [after,sortArgs,applyOp,withPC,Piece.next,S.get,S.put,S.ptr,S.base,Bank.retrieve,
      base,Nat.mod_eq_of_lt cap,size,Nat.mod_eq_of_lt lim]

end A64.ISA.Mesh
