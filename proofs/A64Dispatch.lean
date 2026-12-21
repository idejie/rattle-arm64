import A64Transfer
namespace A64.ISA.Pass
open Count Radix A64.Data

def lenReg (stage : Nat) := if stage < 6 then 23 else 24

def dispatch (n stage : Nat) : List Op :=
  let d := if n = 3 then 9 else 10
  let e := if n = 3 then 10 else 9
  let a := lenReg stage
  [.literal d 0,.literal 8 (if n = 3 then 0xaaaaaaaaaaaaaaaa else 0xcccccccccccccccc),
   .low16 8 (if n = 3 then 0xaaab else 0xcccd),.high 8 a 8,
   .field 8 8 (if n = 3 then 1 else 2) (if n = 3 then 63 else 62),
   .plus 8 8 8 (if n = 3 then 1 else 2),.sub 8 a 8 false false,
   .addImm e 8 1,.sub 31 e n true true,.select 8 31 8 0 true,.sub 31 a (n-1) true true]

def enter (n stage : Nat) : List Op :=
  if n = 3 then [.literal 9 0,.sub 11 22 8 false false,.addImm 12 (srcReg stage) 16]
  else [.literal 10 0,.addImm 11 (srcReg stage) 16,.sub 12 8 22 false false]

structure Dispatch where
  branch : Piece
  setup : Piece
  skip : Nat

def Dispatch.Valid (p : Program) (d : Dispatch) (r : Count.Route) :=
  (r.n = 3 ∨ r.n = 5) ∧
  d.branch.Valid p (dispatch r.n r.stage) [.test d.skip 3] ∧
  d.branch.next = d.setup.pc ∧ d.setup.Valid p (enter r.n r.stage) [] ∧
  d.setup.endPC = r.pc

theorem hi3 (x : Nat) (small : x < M) :
    (x*12297829382473034411/2^64%M/2%2^63)%M = x/3 := by
  have h : x*12297829382473034411/2^64 < M := by unfold M at *;omega
  rw [Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt (by unfold M at *;omega : x*12297829382473034411/2^64/2 < 2^63)]
  rw [Nat.mod_eq_of_lt (by unfold M at *; omega)]
  exact highQuot_eq 3 x (by decide) small

theorem hi5 (x : Nat) (small : x < M) :
    (x*14757395258967641293/2^64%M/4%2^62)%M = x/5 := by
  have h : x*14757395258967641293/2^64 < M := by unfold M at *;omega
  rw [Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt (by unfold M at *;omega : x*14757395258967641293/2^64/4 < 2^62)]
  rw [Nat.mod_eq_of_lt (by unfold M at *; omega)]
  exact highQuot_eq 5 x (by decide) small

def Ready (r : Count.Route) (s : S) (src done rem : Nat) :=
  s.get 8 = rem ∧ (s.get (if r.n = 3 then 10 else 9) = r.n ↔ rem = 0) ∧
  (r.n = 3 → s.get 12 = (src+16)%M ∧ s.get 11 = done ∧ s.get 9 = 0 ∧ s.get 10 < M) ∧
  (r.n ≠ 3 → s.get 11 = (src+bias r.n)%M ∧ s.get 12 = minus 0 done ∧ s.get 10 = 0)

def Same (s u : S) := u.ram = s.ram ∧ ∀ i, 13 ≤ i → u.get i = s.get i

def divOps (n stage : Nat) := (dispatch n stage).take 6
def remOps (n stage : Nat) := (dispatch n stage).drop 6

theorem division (n stage : Nat) (s : S) (width : n = 3 ∨ n = 5)
    (x : Nat) (h : s.get (lenReg stage) = x) (small : x < M) :
    let u := (divOps n stage).foldl applyOp s
    u.get 8 = x/n*n ∧ u.get (if n = 3 then 9 else 10) = 0 ∧ u.trap = s.trap ∧ u.ram = s.ram ∧
      ∀ i, 11 ≤ i → u.get i = s.get i := by
  have big : x < 18446744073709551616 := small
  have h3 := hi3 x small
  have h5 := hi5 x small
  simp [M] at h3 h5
  unfold lenReg at *
  split at h <;> rename_i mode
  all_goals rcases width with rfl|rfl
  all_goals
    simp [S.get] at h
    simp [divOps,dispatch,lenReg,mode,applyOp,S.put,S.get,Bank.retrieve,h,M,h3,h5]
    constructor
    · omega
    · intro i hi
      simp [show 8 ≠ i by omega,show 10 ≠ i by omega,show 9 ≠ i by omega]

set_option maxRecDepth 8192 in
theorem remainder (n stage : Nat) (s : S) (width : n = 3 ∨ n = 5)
    (len : Nat) (h : s.get (lenReg stage) = len-1) (large : 0 < len) (small : len < M)
    (prod : s.get 8 = (len-1)/n*n) :
    let u := (remOps n stage).foldl applyOp s
    u.get 8 = len%n ∧ (u.get (if n = 3 then 10 else 9) = n ↔ len%n = 0) ∧
    (n = 3 → u.get 10 < M) ∧ cond u.flags 3 = decide (len < n) ∧
    u.get (if n = 3 then 9 else 10) = s.get (if n = 3 then 9 else 10) ∧
    u.trap = s.trap ∧ u.ram = s.ram ∧ ∀ i, 11 ≤ i → u.get i = s.get i := by
  unfold lenReg at *
  split at h <;> rename_i mode
  all_goals rcases width with rfl|rfl
  all_goals
    simp [S.get] at h prod
    have diff3 : minus (len-1) ((len-1)/3 * 3) % M = (len-1)%3 := by
      unfold minus M at *; omega
    have diff5 : minus (len-1) ((len-1)/5 * 5) % M = (len-1)%5 := by
      unfold minus M at *; omega
    simp [minus,M] at diff3 diff5
    simp [remOps,dispatch,lenReg,mode,applyOp,S.put,S.get,S.base,S.ptr,Bank.retrieve,
      h,prod,cmp,cond,minus,M,diff3,diff5]
    unfold M at small
    repeat' apply And.intro
    all_goals first | (apply Bool.eq_iff_iff.mpr; simp;omega) | omega | (split <;> omega) |
      (intro i hi; simp [show 8 ≠ i by omega,show 10 ≠ i by omega,show 9 ≠ i by omega])

end A64.ISA.Pass
