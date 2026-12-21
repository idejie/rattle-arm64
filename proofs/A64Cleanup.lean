import A64Reload
namespace A64.ISA
open A64.Data

/-- The sparse tail may need one more branch to reach the shared release
    block. The bulk exit and both dense exits already target that block. -/
structure Cleanup where
  jump : Piece
  hist : Piece
  tmp : Piece

def freeOps (i : Nat) : List Op := [.logic 0 31 i 1]

def Cleanup.Valid (img : Image) (tail : Tail) (c : Cleanup) :=
  let p : Program := ⟨fetch img, fun _ => none⟩
  c.jump.Valid p [] [.branch c.hist.pc false] ∧
  c.hist.Valid p (freeOps 21) [.branch img.free true] ∧ c.hist.next = c.tmp.pc ∧
  c.tmp.Valid p (freeOps 20) [] ∧ c.tmp.endPC = tail.pc

def Cleanup.cost (c : Cleanup) (tail : Tail) (pc : Nat) :=
  (if pc = c.hist.pc then 0 else c.jump.body.length+1) +
    ((c.hist.body.length+1+1)+c.tmp.body.length+(tail.body.length+1+1))

theorem release (img : Image) (e : Env) (tail : Tail) (v : tail.Valid img)
    (c : Cleanup) (valid : c.Valid img tail) (t : S) (pc : t.pc = c.hist.pc)
    (live : t.trap = false) (bound : t.get 21 < M) :
    ∃ u, steps (program img e) (c.hist.body.length+1+1) t = some u ∧
      u.pc = c.tmp.pc ∧ u.trap = false ∧ u.sp = t.sp ∧ u.ram = t.ram ∧
      u.calls = .free (t.get 21) :: t.calls ∧ (∀ i, 19 ≤ i → i ≤ 29 → u.get i = t.get i) := by
  obtain ⟨_,b,loc,_⟩ := valid
  unfold Piece.Valid at b
  rw [block_ext ⟨fetch img,fun _ => none⟩ (program img e) rfl] at b
  let w := (withPC ((freeOps 21).foldl applyOp t) c.hist.next).put 30 c.hist.next
  have path : steps (program img e) (c.hist.body.length+1) t = some (withPC w img.free) :=
    Piece.exec b pc live
  obtain ⟨u,call,back,sp,ram,ok,calls,keep⟩ := final_free img e tail v w live
  have arg : w.get 0 = t.get 21 := by
    simp [S.get] at bound
    simp [w,freeOps,applyOp,withPC,S.put,S.get,Bank.retrieve,Nat.mod_eq_of_lt bound]
  rw [arg] at calls
  refine ⟨u,by rw [steps_add,path,Option.some_bind,steps,call];rfl,back.trans ?_,ok,sp,ram,calls,?_⟩
  · rw [← loc];simp [w,withPC,S.put,S.get,Bank.retrieve,Piece.next]
  intro i a b
  rw [keep i (by omega) b]
  simp (disch := omega) [w,freeOps,applyOp,withPC,S.get,S.put,Bank.retrieve,if_neg]

theorem cleanup_run (img : Image) (e : Env) (tail : Tail) (v : tail.Valid img)
    (c : Cleanup) (valid : c.Valid img tail) (s t : S) (h : SavedFrame s t)
    (space : 80 ≤ s.sp) (small : s.sp < M) (bounded : ∀ i, s.get i < M)
    (pc : t.pc = c.hist.pc ∨ t.pc = c.jump.pc) (live : t.trap = false)
    (hist : t.get 21 < M) (tmp : t.get 20 < M) :
    ∃ r, steps (program img e) (c.cost tail t.pc) t = some r ∧
      r.pc = s.get 30 ∧ r.sp = s.sp ∧ r.ram = t.ram ∧ r.trap = false ∧
      r.calls = .free (t.get 20) :: .free (t.get 21) :: t.calls ∧
      ∀ i, 19 ≤ i → i ≤ 29 → r.get i = s.get i := by
  have j := valid.1
  have b := valid.2.2.2.1
  unfold Piece.Valid at j b
  rw [block_ext ⟨fetch img,fun _ => none⟩ (program img e) rfl] at j b
  let a := withPC t c.hist.pc
  have enter : steps (program img e) (if t.pc = c.hist.pc then 0 else c.jump.body.length+1) t =
      some a := by
    split
    next eq => rw [steps];simp [a,withPC,← eq]
    next ne => exact Piece.exec j (pc.resolve_left ne) live
  obtain ⟨u,path,loc,ok,sp,ram,calls,keep⟩ := release img e tail v c valid a rfl live hist
  let w := (freeOps 20).foldl applyOp u
  have frame : SavedFrame s w := by
    refine ⟨sp.trans h.sp,?_,fun x l r => by change u.ram.get x = _;rw [ram];exact h.cells x l r⟩
    intro i lo hi
    rw [← h.keep i lo hi,show t.get i = u.get i from (keep i (by omega) (by omega)).symm]
    simp (disch := omega) [w,freeOps,applyOp,S.put,S.get,Bank.retrieve,if_neg]
  have arg : w.get 0 = t.get 20 := by
    have hp : u.get 20 = t.get 20 := keep 20 (by decide) (by decide)
    simp [S.get] at hp tmp
    simp [w,freeOps,applyOp,S.put,S.get,Bank.retrieve,hp,Nat.mod_eq_of_lt tmp]
  have move : steps (program img e) c.tmp.body.length u = some (withPC w tail.pc) := by
    rw [← valid.2.2.2.2];exact Piece.exec b loc ok
  obtain ⟨r,last,back,stack,memory,good,log,regs⟩ := tail_return img e tail v w ok
  obtain ⟨stack',regs'⟩ := frame.restore space small bounded
  rw [pop_arg,arg,pop_calls] at log
  refine ⟨r,?_,back.trans (regs' 30 (by decide) (by decide)),stack.trans stack',memory.trans ram,
    good,log.trans (congrArg (List.cons (Call.free (t.get 20))) calls),
    fun i lo hi => (regs i lo hi).trans (regs' i lo (by omega))⟩
  rw [Cleanup.cost,steps_add,enter,Option.some_bind,steps_add,steps_add,path,Option.some_bind,move]
  exact last
end A64.ISA
