import A64Reset
namespace A64.ISA.Pass
open A64.Data Radix Count

def six (a : Nat) : List Op :=
  [.literal 10 0,.literal 8 0xaaaaaaaaaaaaaaaa,.low16 8 0xaaab,.high 8 a 8,
   .field 8 8 2 62,.literal 9 6,.msub 8 8 9 a,.addImm 9 8 1,
   .sub 31 9 6 true true,.select 8 31 8 0 true,.sub 31 a 5 true true]

def countOps (n stage : Nat) := if n = 6 then six (lenReg stage) else dispatch 5 stage

def startOps (n stage : Nat) : List Op :=
  [.literal 10 0,.addImm 11 (srcReg stage) (bias n),.sub 12 8 22 false false]

structure Head where
  branch : Piece
  setup : Piece
  skip : Piece

def Head.Body (p : Program) (r : Route) (d : Head) (ops : List Op) :=
  (r.count.n = 5 ∨ r.count.n = 6) ∧
  d.branch.Valid p ops [.test d.skip.pc 3] ∧
  d.branch.next = d.setup.pc ∧ d.setup.Valid p (startOps r.count.n r.count.stage) [] ∧
  d.setup.endPC = r.count.pc ∧
  d.skip.Valid p (cmpOps r.count.n) [.test r.split.skip 0] ∧ d.skip.next = r.split.addr.pc

abbrev Head.Valid (p : Program) (r : Route) (d : Head) :=
  d.Body p r (countOps r.count.n r.count.stage)

theorem hi6 (x : Nat) (small : x < M) :
    (x*12297829382473034411/2^64%M/4%2^62)%M = x/6 := by
  have h : x*12297829382473034411/2^64 < M := by unfold M at *;omega
  rw [Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt (by unfold M at *;omega : x*12297829382473034411/2^64/4 < 2^62)]
  rw [Nat.mod_eq_of_lt (by unfold M at *; omega)]
  exact highQuot_eq 6 x (by decide) small

structure Prepared (n len : Nat) (s t : S) : Prop where
  off : t.get 8 = len%n
  tag : t.get 9 = n ↔ len%n = 0
  zero : t.get 10 = 0
  flag : cond t.flags 3 = decide (len < n)
  live : t.trap = s.trap
  ram : t.ram = s.ram
  keep : ∀ i, 11 ≤ i → t.get i = s.get i

theorem div6 (a : Nat) (wa : a = 23 ∨ a = 24) (s : S) (x : Nat) (h : s.get a = x) (cap : x < M) : let u := ((six a).take 6).foldl applyOp s
               u.get 8 = x/6 ∧ u.get 9 = 6 ∧ u.get 10 = 0 ∧ u.trap = s.trap ∧
                u.ram = s.ram ∧ ∀ i, 11 ≤ i → u.get i = s.get i := by
    have div := hi6 x cap
    simp [M] at div
    rcases wa with rfl|rfl
    all_goals simp [S.get] at h
    all_goals simp only [six,List.take_succ_cons,List.take_zero,List.foldl_cons,List.foldl_nil]
    all_goals simp [six,applyOp,S.put,S.get,Bank.retrieve,h,M,div]
    all_goals intro i hi;simp [show 8 ≠ i by omega,show 9 ≠ i by omega,show 10 ≠ i by omega]

theorem prep6 (a : Nat) (wa : a = 23 ∨ a = 24) (s : S) (len : Nat) (h : s.get a = len-1) (pos : 0 < len) (cap : len < M) :
    Prepared 6 len s ((six a).foldl applyOp s) := by
  have prod : (len-1)/6*6%M = (len-1)/6*6 := Nat.mod_eq_of_lt (by omega)
  have diff : minus (len-1) ((len-1)/6 * 6) % M = (len-1)%6 := by unfold minus M at *;omega
  simp [S.get] at h
  simp [minus,M] at prod diff
  have first := div6 a wa s (len-1) (by simpa [S.get] using h) (by omega)
  rw [← List.take_append_drop 6 (six a),List.foldl_append]
  generalize ((six a).take 6).foldl applyOp s = u at first ⊢
  obtain ⟨q,w,z,t,m,g⟩ := first
  have l := g a (by omega)
  simp [S.get,h] at q w z l
  rcases wa with rfl|rfl <;> simp at l <;> constructor
  all_goals simp [six,applyOp,S.put,S.get,S.ptr,S.base,Bank.retrieve,q,w,z,t,m,l,M,prod,diff,minus,cmp,cond]
  all_goals
    unfold M at cap
    first | omega | (split <;> omega) | (apply Bool.eq_iff_iff.mpr;simp;omega) |
      (intro i hi; simp [show 8 ≠ i by omega,show 9 ≠ i by omega];exact g i hi)

theorem prep (r : Count.Route) (s : S) (len : Nat) (h : s.get (lenReg r.stage) = len-1)
    (pos : 0 < len) (cap : len < M) (width : r.n = 5 ∨ r.n = 6) :
    Prepared r.n len s ((countOps r.n r.stage).foldl applyOp s) := by
  rcases width with eq|eq
  · rw [eq,countOps,if_neg (by decide : (5:Nat) ≠ 6)]
    have split : dispatch 5 r.stage = divOps 5 r.stage ++ remOps 5 r.stage :=
      (List.take_append_drop 6 _).symm
    rw [split,List.foldl_append]
    obtain ⟨prod,zero,ok,ram,save⟩ := division 5 _ s (by decide) _ h (by omega)
    generalize (divOps 5 r.stage).foldl applyOp s = u at prod zero ok ram save ⊢
    obtain ⟨off,test,_,flag,z,alive,mem,regs⟩ := remainder 5 _ u (by decide) len
      ((save _ (by unfold lenReg;split <;> decide : 11 ≤ lenReg r.stage)).trans h) pos cap prod
    exact ⟨off,test,z.trans zero,flag,alive.trans ok,mem.trans ram,
      fun i hi => (regs i hi).trans (save i hi)⟩
  · rw [eq,countOps,if_pos rfl]
    exact prep6 _ (by unfold lenReg;split <;> simp) s len h pos cap

theorem begin_batch (r : Count.Route) (s : S) (len : Nat)
    (width : r.n = 5 ∨ r.n = 6) (n : s.get 22 = len) (cap : len < M)
    (off : s.get 8 = len%r.n) (test : s.get 9 = r.n ↔ len%r.n = 0) :
    let t := (startOps r.n r.stage).foldl applyOp s
    Ready r t (s.get (srcReg r.stage)) (len-len%r.n) (len%r.n) ∧ Same s t ∧ t.trap = s.trap := by
  have src : srcReg r.stage ≠ 31 := by unfold srcReg;omega
  have b : 10 ≠ srcReg r.stage := by unfold srcReg;omega
  rcases width with w|w
  all_goals
    simp [w,S.get] at off test n
    simp [Ready,Same,startOps,w,bias,applyOp,S.base,S.get,S.ptr,S.put,Bank.retrieve,src,b,n,off,test]
    repeat' apply And.intro
    all_goals first | (unfold minus M at *;omega) |
      (intro i hi; simp [show 10 ≠ i by omega,show 11 ≠ i by omega,show 12 ≠ i by omega])
end A64.ISA.Pass
