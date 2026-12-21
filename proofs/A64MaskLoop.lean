import A64MaskBlock
namespace A64.ISA.Mask
open A64.Data Radix

def cells (s : S) (a : Nat) : Buffer := fun i => s.read (a+i*8)

set_option maxHeartbeats 3000000 in
theorem vector_eq (s : S) (a : Nat) (ptr : s.get 9 = a+32) (cap : a+64 < M) :
    reduce (lanes (vecStep s)) = reduce (vectorGroup (lanes s) (cells s a)) := by
  have back : (a+(32+(M-32)))%M = a := by unfold M at *; omega
  simp [S.get] at ptr
  rw [reduce_eq,reduce_eq]
  simp [vecStep,neon,lanes,applyOp,S.ptr,S.put,S.base,S.get,Bank.retrieve,
    S.vput,S.vec,Std.HashMap.getElem?_insert,ptr,back,vor,vand,BitVec.ofNat_or,
    BitVec.ofNat_and,vectorGroup,groupWith,vectorBody,vectorStep,one,cells,Nat.add_assoc,S.read]
  <;> rfl

structure Span (s : S) (a : Nat) (xs : List Nat) : Prop where
  cap : a+xs.length*8 < M
  keys : ∀ i, i < xs.length → cells s a i = source xs i

theorem Span.drop {s t : S} {a : Nat} {xs : List Nat} (h : Span s a xs)
    (ram : t.ram = s.ram) (n : Nat) (fit : n ≤ xs.length) :
    Span t (a+n*8) (xs.drop n) := by
  have := h.cap
  refine ⟨by simp; omega,?_⟩
  intro i hi
  simp at hi
  have e := h.keys (n+i) (by omega)
  simp only [cells,S.read,source,List.getElem?_drop,ram,
    show a+n*8+i*8 = a+(n+i)*8 by omega] at *
  exact e

def Frame (s t : S) :=
  t.ram = s.ram ∧ t.sp = s.sp ∧ t.calls = s.calls ∧
  ∀ i, i ≠ 8 → i ≠ 9 → i ≠ 10 → i ≠ 21 → i ≠ 23 → t.get i = s.get i

theorem Frame.trans {s u t : S} (f : Frame s u) (g : Frame u t) : Frame s t :=
  ⟨g.1.trans f.1,g.2.1.trans f.2.1,g.2.2.1.trans f.2.2.1,
    fun i a b c d e => (g.2.2.2 i a b c d e).trans (f.2.2.2 i a b c d e)⟩

def latch (r : Piece) (s : S) := applyOp (withPC s r.endPC) (.test r.pc 1)

theorem latch_eq (r : Piece) (s : S) (x n : Nat) (h : s.flags = cmp x n) :
    latch r s = {s with pc := if x = n then r.next else r.pc} := by
  by_cases e : x = n <;> simp [latch,applyOp,withPC,cond,h,cmp,e,Piece.next]


structure Core where
  x : Bank
  flags : Flags
  ram : Bank
  sp : Nat
  calls : List Data.Call
  trap : Bool

def core (s : S) : Core := ⟨s.x,s.flags,s.ram,s.sp,s.calls,s.trap⟩

theorem logic_core (s : S) (d a b : Nat) (u w : Bool) :
    core (applyOp s (.vlogic d a b u w)) = core s := rfl
theorem pair_core (s : S) :
    core (applyOp s (.pair 16 17 9 (M-32) 2 true true)) = core s := rfl
theorem advance_core (s : S) :
    core (applyOp s (.pair 18 19 9 64 1 true true)) =
      {core s with x := (core s).x.insert 9 (((core s).x.get 9+64)%M)} := by simp [core,applyOp,S.base,S.get,S.ptr,S.put,S.vput]
theorem dec_core (s : S) :
    core (applyOp s (.sub 10 10 8 true true)) =
      {core s with x := (core s).x.insert 10 (minus ((core s).x.get 10) 8 % M), flags := cmp ((core s).x.get 10) 8} := rfl

theorem vec_regs (s : S) :
    (vecStep s).flags = cmp (s.get 10) 8 ∧
    (vecStep s).get 9 = (s.get 9+64)%M ∧
    (vecStep s).get 10 = minus (s.get 10) 8 % M ∧
    (vecStep s).get 8 = s.get 8 ∧ Frame s (vecStep s) ∧ (vecStep s).trap = s.trap := by
  have h : core (vecStep s) =
      {core s with x := (s.x.insert 9 ((s.x.get 9+64)%M)).insert 10 (minus (s.x.get 10) 8 % M), flags := cmp (s.x.get 10) 8} := by
    simp only [vecStep,neon,List.foldl_cons,List.foldl_nil,dec_core,logic_core,advance_core,pair_core]
    simp [core,Bank.retrieve]
  generalize vecStep s = t at *
  simp only [core,Core.mk.injEq] at h
  obtain ⟨x,f,b,sp,c,tr⟩ := h
  simp [Frame,S.get,x,f,b,sp,c,tr,Bank.retrieve]
  intro i a b c d e
  simp [Ne.symm b,Ne.symm c]

theorem one_regs (s : S) :
    (oneStep s).flags = cmp (s.get 9) 1 ∧
    (oneStep s).get 8 = (s.get 8+8)%M ∧
    (oneStep s).get 9 = minus (s.get 9) 1 % M ∧ Frame s (oneStep s) := by
  unfold Frame
  repeat' apply And.intro
  all_goals try (intro i a b c d e; replace a := Ne.symm a; replace b := Ne.symm b; replace c := Ne.symm c; replace d := Ne.symm d; replace e := Ne.symm e; simp [vecStep,oneStep,neon,single,applyOp,S.base,S.get,S.ptr,S.put,S.vput,Bank.retrieve,a,b,c,d,e])
  all_goals simp [oneStep,single,applyOp,S.base,S.get,S.ptr,S.put,Bank.retrieve]

end A64.ISA.Mask
