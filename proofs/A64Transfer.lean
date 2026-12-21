import A64Handoff
namespace A64.ISA.Pass
open A64.Data Radix Count

def srcReg (stage : Nat) := 19 + stage%2
def testOps (n : Nat) : List Op :=
  if n = 3 then [.sub 31 10 3 true true]
  else [.sub 10 31 10 false false,.sub 31 9 n true true]
def address (n stage : Nat) : List Op :=
  [.plus 9 (srcReg stage) (if n = 3 then 9 else 10) 3]

structure Split where
  test : Piece
  addr : Piece
  skip : Nat

def Split.Valid (p : Program) (b : Split) (r t : Count.Route) :=
  (r.n = 3 ∨ r.n = 5 ∨ r.n = 6) ∧ r.stage = t.stage ∧ t.n = 1 ∧
  r.exitPC = b.test.pc ∧ b.test.Valid p (testOps r.n) [.test b.skip 0] ∧
  b.test.next = b.addr.pc ∧ b.addr.Valid p (address r.n r.stage) [] ∧ b.addr.endPC = t.pc

def Split.cost (b : Split) (rem : Nat) :=
  b.test.body.length+1+(if rem = 0 then 0 else b.addr.body.length)

def AtSplit (r : Count.Route) (s : S) (src done rem : Nat) :=
  s.get (srcReg r.stage) = src ∧ s.get 8 = rem ∧
  (s.get (if r.n = 3 then 10 else 9) = r.n ↔ rem = 0) ∧ s.get 10 < M ∧
  (if r.n = 3 then s.get 9 = done else s.get 10 = minus 0 done)

def Go (r : Count.Route) (b : Split) (s : S) :=
  applyOp (withPC ((testOps r.n).foldl applyOp s) b.test.endPC) (.test b.skip 0)

def Preserve (s u : S) := u.ram = s.ram ∧ ∀ i, i ≠ 9 → i ≠ 10 → u.get i = s.get i

theorem check (r : Count.Route) (b : Split) (s : S) (src done rem : Nat)
    (h : AtSplit r s src done rem) (cap : src+done*8 < M) :
    let u := Go r b s
    u.pc = (if rem = 0 then b.skip else b.test.next) ∧ u.trap = s.trap ∧
    Preserve s u ∧ u.get (if r.n = 3 then 9 else 10) = done ∧ u.get 10 < M := by
  obtain ⟨_,_,test,bound,idx⟩ := h
  have neg : minus 0 (minus 0 done)%M = done := by unfold minus M at *; omega
  have small : done < M := by omega
  by_cases n : r.n = 3
  all_goals
    simp [n,S.get] at test bound idx
    simp [Go,testOps,n,withPC,applyOp,S.base,S.put,S.get,cmp,cond,idx,neg,
      Piece.next,Preserve,Bank.retrieve]
    split <;> simp [Bank.retrieve,idx,neg] <;> try omega
    all_goals
      repeat' apply And.intro
      all_goals first | omega | (split <;> first | rfl | omega) |
        (intro i a c; simp [Ne.symm c])

theorem transfer (p : Program) (r t : Count.Route) (b : Split) (v : b.Valid p r t)
    (s : S) (src done rem : Nat) (pc : s.pc = r.exitPC) (live : s.trap = false)
    (h : AtSplit r s src done rem) (cap : src+done*8 < M) :
    ∃ u, steps p (b.cost rem) s = some u ∧ u.pc = (if rem = 0 then b.skip else t.pc) ∧
      u.trap = false ∧ Preserve s u ∧ u.get 8 = rem ∧ (rem ≠ 0 → u.get 9 = src+done*8) ∧ u.get 10 < M := by
  obtain ⟨_,_,_,loc,test,eq,addr,stop⟩ := v
  have path : steps p (b.test.body.length+1) s = some (Go r b s) :=
    Mask.test_steps test (pc.trans loc) live
  obtain ⟨exit,ok,keep,idx,small⟩ := check r b s src done rem h cap
  generalize Go r b s = u at path exit ok keep idx small
  have off := (keep.2 8 (by decide) (by decide)).trans h.2.1
  by_cases zero : rem = 0
  · exact ⟨u,by simpa [Split.cost,zero] using path,by simpa [zero] using exit,
      ok.trans live,keep,off,by simp [zero],small⟩
  have start := (exit.trans (if_neg zero)).trans eq
  let w := withPC ((address r.n r.stage).foldl applyOp u) b.addr.endPC
  have next : steps p b.addr.body.length u = some w := Piece.exec addr start (ok.trans live)
  have base := (keep.2 (srcReg r.stage) (by unfold srcReg;omega) (by unfold srcReg;omega)).trans h.1
  have saved (i : Nat) (a : i ≠ 9) : w.get i = u.get i := by
    simp [w,address,withPC,applyOp,S.get,S.put,Bank.retrieve,Ne.symm a]
  refine ⟨w,by rw [Split.cost,if_neg zero,steps_add,path]; exact next,
    by simp [w,withPC,zero,stop],ok.trans live,
    ⟨keep.1,fun i a c => (saved i a).trans (keep.2 i a c)⟩,(saved 8 (by decide)).trans off,?_,
    by rw [saved 10 (by decide)];exact small⟩
  intro _
  simp [w,withPC,address,applyOp,base,idx,S.put]
  simp [S.get,Bank.retrieve,Nat.mod_eq_of_lt cap]

end A64.ISA.Pass
