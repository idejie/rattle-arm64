import A64Scatter
namespace A64.ISA
open Radix A64.Data

/-- A physical straight-line fragment and its optional terminal branch. -/
structure Piece where
  pc : Nat
  body : List Op

def Piece.endPC (b : Piece) := bump b.pc b.body.length
def Piece.next (b : Piece) := (b.endPC+4)%M

def straight : Op → Bool
  | .load32 .. | .pair32 .. | .cmp32 .. | .orShift .. | .mem _ _ _ 1 false false false
  | .top16 .. | .ccmpImm .. | .nop | .literal .. | .low16 .. | .field .. | .left .. | .mask .. | .logic ..
  | .plus .. | .addImm .. | .ccmp .. | .select .. | .high .. | .msub ..
  | .splat .. | .vlogic .. | .extract .. | .fmov ..
  | .sub _ _ 1 true false | .sub _ _ _ true true | .sub _ _ _ false true | .sub _ _ _ false false
  | .pair _ _ _ _ 2 true true | .pair _ _ _ _ 1 true true
  | .mem 10 8 8 1 false true true => true
  | _ => false

def Piece.Valid (p : Program) (b : Piece) (ops last : List Op) :=
  b.pc < M ∧ block p (b.body.length+last.length) b.pc = some (b.body ++ last) ∧
  padded b.body = ops ∧ ops.all straight = true

set_option maxHeartbeats 2500000 in
theorem independentPC (o : Op) (h : straight o = true) (s : S) (a : Nat) :
    applyOp {s with pc := a} o = {applyOp s o with pc := (a+4)%M} := by
  unfold straight at h
  split at h <;> first | contradiction | rfl | (simp [applyOp,S.ptr,S.put,S.vput]; (repeat' split) <;> rfl)

theorem Piece.exec {p : Program} {b : Piece} {ops last : List Op}
    (v : b.Valid p ops last) {s : S} (pc : s.pc = b.pc) (live : s.trap = false) :
    steps p (b.body.length+last.length) s =
      some (last.foldl applyOp (withPC (ops.foldl applyOp s) b.endPC)) := by
  obtain ⟨cap,raw,eq,ok⟩ := v
  rw [← pc] at raw
  have sim := simulate _ _ _ _ live raw
  have pad := pad_general b.body s s.pc (by omega) (by
    intro op mem u a
    by_cases e : op = .nop
    · subst op; rfl
    have hh : op ∈ padded b.body := List.mem_filter.mpr ⟨mem,by simp [e]⟩
    rw [eq] at hh
    exact independentPC op (List.all_eq_true.mp ok op hh) u a)
  rw [eq] at pad
  change b.body.foldl applyOp s = _ at pad
  rw [List.length_append,List.foldl_append,pad,pc] at sim
  exact sim

namespace Mask

def neon : List Op :=
  [.pair 16 17 9 (M-32) 2 true true,.vlogic 1 16 1 true true,.vlogic 5 17 5 true true,
   .pair 18 19 9 64 1 true true,.vlogic 6 18 6 true true,.vlogic 7 19 7 true true,
   .vlogic 0 16 0 false true,.vlogic 2 17 2 false true,.vlogic 3 18 3 false true,
   .vlogic 4 19 4 false true,.sub 10 10 8 true true]

def foldOps : List Op :=
  [.vlogic 1 5 1 true true,.vlogic 1 6 1 true true,.vlogic 1 7 1 true true,
   .extract 5 1 1,.vlogic 1 1 5 true false,.fmov 21 1,
   .vlogic 0 2 0 false true,.vlogic 0 3 0 false true,.vlogic 0 4 0 false true,
   .extract 1 0 0,.vlogic 0 0 1 false false,.fmov 23 0,.sub 31 22 8 false true]

def tailOps : List Op := [.sub 9 22 8 false false,.plus 8 19 8 3]
def single : List Op :=
  [.mem 10 8 8 1 false true true,.logic 21 10 21 1,.logic 23 10 23 0,.sub 9 9 1 true true]

def lanes (s : S) : Vectors := fun i => (BitVec.ofNat 64 (s.vec i).1,BitVec.ofNat 64 (s.vec i).2)
def acc (s : S) : Pair := (BitVec.ofNat 64 (s.get 21),BitVec.ofNat 64 (s.get 23))

@[simp] theorem vget (s : S) (d i : Nat) (v : Vec) :
    (s.vput d v).vec i = if d = i then v else s.vec i := by
  by_cases eq : d = i <;> simp [S.vec,S.vput,Std.HashMap.getElem?_insert,eq]
@[simp] theorem qpc (s : S) (pc : Nat) : ({s with pc} : S).vec = s.vec := rfl
@[simp] theorem qx (s : S) (x : Bank) : ({s with x} : S).vec = s.vec := rfl

theorem trunc (x : Nat) : BitVec.ofNat 64 (x%M) = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, M, Nat.mod_mod]

def vecStep (s : S) := neon.foldl applyOp s
def horStep (s : S) := foldOps.foldl applyOp s
def oneStep (s : S) := single.foldl applyOp s

set_option maxHeartbeats 2000000 in
theorem horizontal_eq (s : S) : acc (horStep s) = reduce (lanes s) := by
  rw [reduce_eq]
  simp [horStep,foldOps,acc,lanes,applyOp,S.put,S.get,Bank.retrieve,vor,vand,
    S.vput,S.vec,Std.HashMap.getElem?_insert,trunc,BitVec.ofNat_or,BitVec.ofNat_and]

theorem scalar_eq (s : S) :
    acc (oneStep s) = merge (one (s.read (s.get 8))) (acc s) := by
  simp [oneStep,single,acc,merge,one,applyOp,S.put,S.ptr,S.base,S.get,Bank.retrieve,
    trunc,BitVec.ofNat_or,BitVec.ofNat_and]

end Mask
end A64.ISA
