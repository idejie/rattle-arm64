import A64Loops

namespace A64.ISA
open A64.Data Radix

structure Prologue where
  select : Piece
  small : Piece
  wide : Piece

def setupOps : List Op := [.logic 22 31 1 1,.logic 19 31 0 1,.sub 31 1 8 true true]
def smallOps : List Op := [.literal 8 0,.literal 21 0,.literal 23 (M-1)]
def wideOps : List Op :=
  [.splat 0 (M-1),.mask 8 22 (M-8),.splat 1 0,.addImm 9 19 32,.logic 10 31 8 1,
   .splat 5 0,.splat 6 0,.splat 7 0,.splat 2 (M-1),.splat 3 (M-1),.splat 4 (M-1)]

def Prologue.Valid (p : Program) (r : Route) (m : Mask.Code) (b : Prologue) :=
  r.target = b.select.pc ∧ b.select.Valid p setupOps [.test b.wide.pc 2] ∧
  b.select.next = b.small.pc ∧ b.small.Valid p smallOps [.branch m.setup.pc false] ∧
  b.wide.Valid p wideOps [] ∧ b.wide.endPC = m.wide.pc

def Prologue.cost (b : Prologue) (n : Nat) :=
  b.select.body.length+1+(if n < 8 then b.small.body.length+1 else b.wide.body.length)

structure Initialized (s t : S) (base len : Nat) : Prop where
  addr : t.get 19 = base
  size : t.get 22 = len
  live : t.trap = false
  ram : t.ram = s.ram
  ctrl : Pass.Control s t s.calls

theorem wide_mask (n : Nat) (small : n < M) : n &&& (M-8) = n/8*8 := by
  rw [show M-8 = (2^61-1)*8 by decide,Count.masked,Nat.mod_eq_of_lt (by unfold M at *;omega)]

set_option maxHeartbeats 500000 in
theorem prologue (p : Program) (r : Route) (m : Mask.Code) (b : Prologue)
    (v : b.Valid p r m) (s : S) (pc : s.pc = r.target) (live : s.trap = false)
    (xs : List Nat) (n : s.get 1 = xs.length) (cap : xs.length < M) (src : s.get 0 < M) :
    ∃ t, steps p (b.cost xs.length) s = some t ∧ Initialized s t (s.get 0) xs.length ∧
      Pass.MaskEntry m xs t := by
  obtain ⟨start,sel,fall,scalar,vector,stop⟩ := v
  have path := Piece.exec sel (pc.trans start) live
  let u := setupOps.foldl applyOp s
  have state : Initialized s u (s.get 0) xs.length ∧ cond u.flags 2 = decide (8 ≤ xs.length) := by
    simp [S.get] at n src
    refine ⟨⟨?_,?_,live,rfl,⟨rfl,rfl,?_⟩⟩,?_⟩
    all_goals simp [u,setupOps,applyOp,S.get,S.base,S.put,Bank.retrieve,cond,cmp,n,
      Nat.mod_eq_of_lt src,Nat.mod_eq_of_lt cap]
    intro j lo hi
    simp [show 19 ≠ j by omega,show 22 ≠ j by omega]
  change steps p (b.select.body.length+1) s =
    some (applyOp (withPC u b.select.endPC) (.test b.wide.pc 2)) at path
  generalize u = a at path state
  obtain ⟨h,flag⟩ := state
  by_cases short : xs.length < 8
  · have first : steps p (b.select.body.length+1) s = some (withPC a b.small.pc) := by
      simpa [applyOp,withPC,flag,show ¬ 8 ≤ xs.length by omega,← fall,Piece.next] using path
    have last := Piece.exec scalar (s := withPC a b.small.pc) rfl h.live
    simp [smallOps,withPC,applyOp,S.put] at last
    rw [Prologue.cost,if_pos short,steps_add,first,Option.some_bind]
    refine ⟨_,last,⟨?_,?_,h.live,h.ram,⟨h.ctrl.sp,h.ctrl.callsEq,?_⟩⟩,
      ⟨by rw [if_pos short],?_,fun _ => ?_,fun bad => False.elim (by omega)⟩⟩
    · simpa [smallOps,withPC,applyOp,S.get,S.put,S.vput,S.ptr,Bank.retrieve] using h.addr
    · simpa [smallOps,withPC,applyOp,S.get,S.put,S.vput,S.ptr,Bank.retrieve] using h.size
    · intro j lo hi
      rw [← h.ctrl.keep j lo hi]
      simp (disch := omega) [smallOps,applyOp,withPC,S.get,S.put,Bank.retrieve,if_neg]
    · simp [smallOps,applyOp,withPC,S.get,S.put,Bank.retrieve,Nat.div_eq_of_lt short]
    · simp [smallOps,applyOp,withPC,Mask.acc,S.get,S.put,Bank.retrieve];decide
  have first : steps p (b.select.body.length+1) s = some (withPC a b.wide.pc) := by
    simpa [applyOp,withPC,flag,show 8 ≤ xs.length by omega] using path
  have last := Piece.exec vector (s := withPC a b.wide.pc) rfl h.live
  simp [wideOps,withPC,applyOp,S.put,S.vput,S.ptr,S.get,S.base,Bank.retrieve] at last
  rw [Prologue.cost,if_neg short,steps_add,first,Option.some_bind]
  refine ⟨_,last,⟨?_,?_,h.live,h.ram,⟨h.ctrl.sp,h.ctrl.callsEq,?_⟩⟩,
    ⟨by rw [if_neg short];exact stop,?_,fun bad => False.elim (short bad),fun _ => ⟨?_,?_,?_⟩⟩⟩
  · simpa [wideOps,withPC,applyOp,S.get,S.put,S.vput,S.ptr,Bank.retrieve] using h.addr
  · simpa [wideOps,withPC,applyOp,S.get,S.put,S.vput,S.ptr,Bank.retrieve] using h.size
  · intro j lo hi
    rw [← h.ctrl.keep j lo hi]
    simp (disch := omega) [wideOps,applyOp,withPC,S.get,S.put,S.vput,S.ptr,Bank.retrieve,if_neg]
  · have size := h.size
    simp [S.get] at size
    simp [wideOps,applyOp,withPC,S.get,S.put,S.vput,S.ptr,Bank.retrieve,size,wide_mask _ cap,
      Nat.mod_eq_of_lt (by omega : xs.length/8*8 < M)]
  · simp [wideOps,applyOp,withPC,S.put,S.vput,S.ptr,Mask.lanes,S.vec,Std.HashMap.getElem?_insert,
      reduce_eq,vor,vand];decide
  · simp [wideOps,applyOp,withPC,S.get,S.base,S.put,S.vput,S.ptr,Bank.retrieve]
  · have size := h.size
    simp [S.get] at size
    simp [wideOps,applyOp,withPC,S.get,S.put,S.vput,S.ptr,Bank.retrieve,size,wide_mask _ cap,
      Nat.mod_eq_of_lt (by omega : xs.length/8*8 < M)]
end A64.ISA
