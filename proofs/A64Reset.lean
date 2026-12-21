import A64Quiet
namespace A64.ISA.Pass
open A64.Data Radix Count

def cleared (s : S) (base bins : Nat) :=
  (List.range bins).foldl (fun u i => u.write (base+i*8) 0) s

theorem clear_cells (s : S) (base bins : Nat) (cap : base+bins*8 < M) :
    let t := cleared s base bins
    (∀ i, i < bins → t.ram.get (base+i*8) = 0) ∧ Outside base bins s t ∧
    t.pc = s.pc ∧ t.trap = s.trap ∧ t.x = s.x ∧ t.sp = s.sp ∧ t.calls = s.calls := by
  induction bins with
  | zero => exact ⟨by simp,fun _ _ => rfl,rfl,rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨inside,out,rest⟩ := ih (by omega)
    have e : cleared s base (n+1) = (cleared s base n).write (base+n*8) 0 := by
      simp [cleared,List.range_succ,List.foldl_append]
    rw [e]
    refine ⟨?_,?_,rest⟩
    · intro i hi
      simp only [S.write,Nat.mod_eq_of_lt (by omega : base+n*8 < M),Bank.retrieve]
      split; rfl
      exact inside i (by omega)
    · intro i hi
      simp only [S.write,Nat.mod_eq_of_lt (by omega : base+n*8 < M),Bank.retrieve]
      rw [if_neg (by omega : base+n*8 ≠ i)]
      exact out i (by omega)

theorem volatile_small (e : Env) (x : Bank) (ids : List Nat) (j : Nat)
    (inside : j ∈ ids) :
    (ids.foldl (fun b i => b.insert i (e.volatile i % M)) x).get j < M := by
  induction ids generalizing x with
  | nil => contradiction
  | cons i ids ih =>
    rw [List.foldl_cons]
    by_cases found : j ∈ ids
    · exact ih _ found
    have eq : j = i := (List.mem_cons.mp inside).resolve_right found
    rw [clobber _ _ _ _ (by intro k hk he;subst k;contradiction),eq,Bank.retrieve,if_pos rfl]
    exact Nat.mod_lt _ (by decide)

def resetOps (dense : Bool) : List Op :=
  if dense then [.addImm 1 25 8,.logic 0 31 21 1]
  else [.logic 0 31 21 1,.literal 1 16384]

def ClearCode (img : Image) (b : Piece) (dense : Bool) :=
  b.Valid (program img ⟨0,0,fun _ => 0⟩) (resetOps dense) [.branch img.clear true] ∧
  fetch img img.clear = none ∧ img.clear ≠ img.malloc ∧ img.clear ≠ img.calloc

def SafeRegs (s t : S) := ∀ i, 18 ≤ i → i ≤ 29 → t.get i = s.get i

theorem reset_run (img : Image) (e : Env) (b : Piece) (dense : Bool)
    (valid : ClearCode img b dense) (base bins : Nat) (s : S)
    (start : s.pc = b.pc) (ok : s.trap = false) (cap : base+bins*8 < M)
    (ptr : s.get 21 = base) (n : bins ≤ 65536)
    (dyn : dense = true → s.get 25+8 = bins*8) (fixed : dense = false → bins = 2048) :
    ∃ t, steps (program img e) (b.body.length+1+1) s = some t ∧
      t.pc = b.next ∧ t.trap = false ∧ t.sp = s.sp ∧
      t.calls = Data.Call.bzero base (bins*8) :: s.calls ∧ SafeRegs s t ∧
      (∀ i, i < 18 → t.get i < M) ∧ (∀ i, i < bins → t.ram.get (base+i*8) = 0) ∧
      Outside base bins s t := by
  obtain ⟨v,missing,m,c⟩ := valid
  unfold Piece.Valid at v
  rw [block_ext (program img ⟨0,0,fun _ => 0⟩) (program img e) rfl] at v
  have path := Piece.exec v start ok
  let u := applyOp (withPC ((resetOps dense).foldl applyOp s) b.endPC) (.branch img.clear true)
  change steps (program img e) (b.body.length+1) s = some u at path
  have regs : u.pc = img.clear ∧ u.trap = false ∧ u.sp = s.sp ∧ u.ram = s.ram ∧
      u.calls = s.calls ∧ u.get 30 = b.next ∧ u.get 0 = base ∧ u.get 1 = bins*8 ∧ SafeRegs s u := by
    simp [S.get] at ptr dyn
    cases d : dense <;> simp [d] at dyn fixed
    all_goals
      simp [u,resetOps,d,applyOp,withPC,Piece.next,S.ptr,S.put,S.get,S.base,Bank.retrieve,SafeRegs,
        ok,dyn,ptr,fixed,show 16384 % M = 16384 by decide,Nat.mod_eq_of_lt (by omega : base < M),
        Nat.mod_eq_of_lt (by omega : bins*8 < M)]
      intro i lo hi
      simp [show 30 ≠ i by omega,show 0 ≠ i by omega,show 1 ≠ i by omega]
  obtain ⟨pc,live,sp,ram,calls,lr,a,size,keep⟩ := regs
  let x := (List.range 18).foldl (fun b i => Bank.insert b i (e.volatile i%M)) u.x
  let w := {u with x,pc := b.next,calls := Data.Call.bzero base (bins*8)::u.calls,flags := {}}
  have no : instruction (program img e) img.clear = none := by simp [instruction,program,missing]
  have call : step (program img e) u = some (cleared w base bins) := by
    simp only [step,live,Bool.false_eq_true,if_false,pc,no]
    simp only [program,missing,Option.isSome_none,Bool.false_eq_true,if_false,m,c,if_true,Option.some_bind]
    simp [invoke,zero,a,size,lr,show bins*8 ≤ 65536*8 by omega,show base+bins*8 ≤ M by omega,
      cleared,w,x,guard]
  obtain ⟨inside,out,ret,tr,bank,stack,log⟩ := clear_cells w base bins cap
  refine ⟨_,by rw [steps_add,path,Option.some_bind,steps,call];rfl,ret,tr.trans live,stack.trans sp,
    log.trans (by simp [w,calls]),?_,?_,inside,fun i hi => (out i hi).trans (by simp [w,ram])⟩
  · intro i lo hi
    rw [← keep i lo hi]
    simp only [S.get,bank]
    rw [show w.x.get i = u.x.get i from clobber e u.x _ i (by intro j hj;simp at hj;omega)]
  · intro i hi
    simp only [S.get,if_neg (by omega : i ≠ 31),bank]
    exact volatile_small e u.x _ i (by simp [hi])
end A64.ISA.Pass
