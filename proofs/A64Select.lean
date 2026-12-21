import A64First
namespace A64.ISA.Pass
open A64.Data Radix

def unionMask (xs : List Nat) := (measure xs).1 ^^^ (measure xs).2
def top (xs : List Nat) := peak (unionMask xs).toNat
def numBins (xs : List Nat) := if dense xs then top xs+1 else 2048
def active (xs : List Nat) : Word :=
  if dense xs then unionMask xs else BitVec.ofNat 64 (xs.length-1)

def maskOps : List Op :=
  [.logic 20 31 0 1,.logic 23 21 23 2,.logic 26 31 23 3,.field 8 23 32 32]
def chooseOps : List Op :=
  [.sub 31 26 8 false true,.select 8 26 8 8 false,.field 9 8 16 48,
   .sub 31 9 0 true true,.ccmp 8 22 0 2]

theorem halves (s : S) (xs : List Nat) (measureOk : Mask.acc s = measure xs)
    (tmp : s.get 0 < M) :
    let t := maskOps.foldl applyOp s
    t.get 20 = s.get 0 ∧ t.get 23 = (unionMask xs).toNat ∧
    t.get 26 = (unionMask xs).toNat%2^32 ∧ t.get 8 = (unionMask xs).toNat/2^32 ∧
    t.get 19 = s.get 19 ∧ t.get 22 = s.get 22 ∧ t.trap = s.trap ∧ t.ram = s.ram := by
  have xor : (s.get 21 ^^^ s.get 23)%M = (unionMask xs).toNat := by
    unfold unionMask
    rw [← measureOk]
    change (s.get 21 ^^^ s.get 23)%M =
      (BitVec.ofNat 64 (s.get 21) ^^^ BitVec.ofNat 64 (s.get 23)).toNat
    rw [← BitVec.ofNat_xor];rfl
  have cap := (unionMask xs).isLt
  simp [S.get] at tmp xor
  simp [maskOps,applyOp,S.get,S.put,Bank.retrieve,Nat.mod_eq_of_lt tmp,xor]
  unfold M;omega

theorem select_peak (s : S) (x : Nat) (cap : x < M)
    (lo : s.get 26 = x%2^32) (hi : s.get 8 = x/2^32) :
    let t := (chooseOps.take 2).foldl applyOp s
    t.get 8 = peak x ∧ t.get 26 = s.get 26 ∧ t.get 22 = s.get 22 ∧
    t.get 19 = s.get 19 ∧ t.get 20 = s.get 20 ∧ t.get 23 = s.get 23 ∧
    t.trap = s.trap ∧ t.ram = s.ram := by
  simp [S.get] at lo hi
  simp [chooseOps,applyOp,S.get,S.put,Bank.retrieve,cond,cmp,lo,hi,peak]
  unfold M at *
  (repeat' split) <;> omega

theorem choose (s : S) (x n : Nat) (cap : x < 2^32)
    (high : s.get 8 = x) (len : s.get 22 = n) :
    let t := (chooseOps.drop 2).foldl applyOp s
    cond t.flags 3 = compact x n ∧ t.get 8 = x ∧ t.get 26 = s.get 26 ∧
    t.get 22 = n ∧ t.get 19 = s.get 19 ∧ t.get 20 = s.get 20 ∧ t.get 23 = s.get 23 ∧
    t.trap = s.trap ∧ t.ram = s.ram := by
  have a : x/65536%281474976710656%M = x/65536 := by unfold M;omega
  simp [S.get] at high len
  simp [chooseOps,applyOp,S.get,S.base,S.put,Bank.retrieve,cond,cmp,high,len,a,compact,flagsOf]
  split <;> simp_all
  · apply Bool.eq_iff_iff.mpr;simp
  · decide

theorem selection (s : S) (xs : List Nat) (measureOk : Mask.acc s = measure xs)
    (tmp : s.get 0 < M) (len : s.get 22 = xs.length) :
    let t := (maskOps++chooseOps).foldl applyOp s
    cond t.flags 3 = dense xs ∧ t.get 8 = top xs ∧ t.get 26 = (unionMask xs).toNat%2^32 ∧
    t.get 22 = xs.length ∧ t.get 19 = s.get 19 ∧ t.get 20 = s.get 0 ∧
    t.get 23 = (unionMask xs).toNat ∧ t.trap = s.trap ∧ t.ram = s.ram := by
  rw [List.foldl_append,← List.take_append_drop 2 chooseOps,List.foldl_append]
  have a := halves s xs measureOk tmp
  generalize maskOps.foldl applyOp s = u at a ⊢
  obtain ⟨tmp',m,lo,hi,x,n,l,r⟩ := a
  have b := select_peak u _ (unionMask xs).isLt lo hi
  generalize (chooseOps.take 2).foldl applyOp u = v at b ⊢
  obtain ⟨peak',q,o,y,z,w,j,k⟩ := b
  have cap : top xs < 2^32 := by
    have := (unionMask xs).isLt
    unfold top peak;dsimp;split <;> omega
  obtain ⟨test,p,a',len',b',c',d',e',f'⟩ := choose v _ _ cap peak' (o.trans (n.trans len))
  refine ⟨?_,p,a'.trans (q.trans lo),len',b'.trans (y.trans x),c'.trans (z.trans tmp'),
    d'.trans (w.trans m),e'.trans (j.trans l),f'.trans (k.trans r)⟩
  rw [test,compact_eq,top,peak_eq];rfl
end A64.ISA.Pass
