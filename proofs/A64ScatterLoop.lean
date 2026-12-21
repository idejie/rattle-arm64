import A64ScatterGroup

namespace A64.ISA.Scatter
open Count A64.Data Radix

def control (n : Nat) : List Op :=
  if n = 3 then [.addImm 9 9 3,.sub 31 11 9 false true] else latchOps n

def Valid (p : Program) (r : Count.Route) :=
  r.pc < M ∧ (r.n = 1 ∨ r.n = 3 ∨ r.n = 5) ∧
  block p (r.ops.length+1) r.pc = some (r.ops ++ [.test r.pc 1]) ∧
  padded r.ops = r.data.map (expand r.stage r.n) ++ control r.n ∧
  check r.n false r.data = true ∧
  Correct r.stage r.n true r.data ∧ logCorrect r.stage r.n r.data ∧
  StoreCorrect r.stage r.n r.data

def leave (r : Count.Route) (s : S) :=
  applyOp (withPC ((control r.n).foldl applyOp s) (bump r.pc r.ops.length)) (.test r.pc 1)

theorem physical (p : Program) (r : Count.Route) (v : Valid p r) (s : S)
    (start : s.pc = r.pc) (live : s.trap = false) :
    steps p (r.ops.length+1) s =
      some (leave r ((r.data.map (expand r.stage r.n)).foldl applyOp s)) := by
  obtain ⟨small,_,raw,eq,_⟩ := v
  rw [← start] at raw
  have sim := simulate p _ s _ live raw
  have pads := pad_general r.ops s s.pc (by omega) (by
    intro op mem u a
    by_cases e : op = .nop
    · subst op; rfl
    have hh : op ∈ padded r.ops := List.mem_filter.mpr ⟨mem,by simp [e]⟩
    rw [eq,List.mem_append] at hh
    rcases hh with h|h
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact independent i _ _ _ _
    · unfold control latchOps at h
      split at h
      · simp at h;rcases h with h|h <;> subst op <;> rfl
      split at h
      · simp at h; subst op; rfl
      · simp at h; rcases h with h|h|h <;> subst op <;> rfl)
  rw [eq,List.foldl_append] at pads
  change r.ops.foldl applyOp s = _ at pads
  rw [List.length_append,List.foldl_append,pads,start] at sim
  exact sim

variable {l : Count.Layout}

structure Cursor (r : Count.Route) (z : Target l) (m : Word) (s : S) : Prop where
  pc : s.pc = if l.len = 0 then r.exitPC else r.pc
  live : s.trap = false
  base : s.get 21 = l.hist
  full : s.get 23 = m.toNat
  low : r.data.any usesLow = true → s.get 26 = m.toNat % 2^32
  dst : s.get (dest r.stage) = z.dst
  tail : r.n = 1 → s.get 8 = l.len ∧ s.get 9 = l.src
  five : r.n = 5 → s.get 11 = (l.src+16)%M ∧ s.get 10 = (s.get 12+l.len)%M ∧ s.get 12 < M
  three : r.n = 3 → s.get 12 = (l.src+16)%M ∧ s.get 11 = s.get 9+l.len ∧ s.get 11 < M

theorem Cursor.config {r : Count.Route} {m : Word} {s : S} {z : Target l}
    (cur : Cursor r z m s) (width : r.n = 1 ∨ r.n = 3 ∨ r.n = 5) (len : r.n ≤ l.len)
    (xs : Buffer) (words : ∀ i, i < l.len → xs i < M) :
    Config z xs m r.stage r.n s.get := by
  refine ⟨⟨len,words,cur.base,cur.full,?_⟩,cur.dst,fun e => (cur.tail e).2,?_⟩
  · intro a b
    have five : r.n = 5 := by omega
    have := l.bound
    rw [(cur.five five).1,Nat.mod_eq_of_lt (by omega),five];rfl
  · intro e
    have := l.bound
    rw [(cur.three e).1,Nat.mod_eq_of_lt (by omega)]

theorem bound (r : Count.Route) (s : S) (h : Bounded r s) : Bounded r (leave r s) := by
  by_cases e : r.n = 3
  · intro i hi
    have old := h i hi
    simp [scratch,e] at hi
    have ni : i ≠ 31 := by omega
    simp [S.get,ni] at old
    simp [leave,control,e,applyOp,withPC,S.ptr,S.put]
    split <;> simp [S.get,ni,Bank.retrieve,show 9 ≠ i by omega,old]
  · simpa only [leave,control,if_neg e,finish] using finish_bound r s h

set_option maxHeartbeats 1400000 in
theorem advance (r : Count.Route) (z : Target l) (m : Word) (s u : S) (c : Cursor r z m s)
    (width : r.n = 1 ∨ r.n = 3 ∨ r.n = 5) (len : r.n ≤ l.len) (f : Frame) (xs : Buffer)
    (h : StateAt z xs m r.n s.get (decide (r.n = 1 ∨ r.n = 3)) u f) :
    Cursor r (z.drop r.n len) m (leave r u) ∧ (leave r u).ram = u.ram := by
  have keep (i : Nat) (hi : 18 ≤ i) : u.get i = s.get i := by
    rw [h.core.keep i (by unfold scratch;omega) (by omega)]
    unfold regs;split <;> simp [put,show i ≠ 12 by omega]
  have mid := (keep 21 (by decide)).trans c.base
  have full := (keep 23 (by decide)).trans c.full
  have low (e : r.data.any usesLow = true) := (keep 26 (by decide)).trans (c.low e)
  have dst := (keep (dest r.stage) (by unfold dest;omega)).trans c.dst
  have live := h.core.live
  have ptr := h.core.post
  have cap := l.bound
  have reg := h.core.keep
  have alt : dest r.stage = 19 ∨ dest r.stage = 20 := by unfold dest;omega
  have d31 : dest r.stage ≠ 31 := by omega
  have d8 : 8 ≠ dest r.stage := by omega
  have d9 : 9 ≠ dest r.stage := by omega
  have d10 : 10 ≠ dest r.stage := by omega
  have d11 : 11 ≠ dest r.stage := by omega
  simp [S.get,d31] at mid full low dst
  rcases width with hn|hn|hn
  · have k8 := reg 8 (by simp [scratch,hn]) (by decide)
    simp [regs,pointer,hn,(c.tail hn).1] at ptr k8
    simp [S.get] at ptr k8
    have diff : minus l.len 1 = l.len-1 := by unfold minus M at *;omega
    have small : l.len-1 < M := by omega
    simp [leave,control,latchOps,hn,applyOp,withPC,S.base,S.get,S.put,cmp,cond,k8,diff,
      Nat.mod_eq_of_lt small]
    split <;> constructor <;> try rfl
    all_goals
      constructor <;> simp [S.get,Bank.retrieve,Target.drop,Count.Layout.drop,hn,mid,full,low,
        live,ptr,Count.Route.exitPC,d31,d8,dst]
      all_goals try (intro x hx he; exact low x hx he)
      all_goals split <;> first | rfl | omega
  · obtain ⟨a,b,d⟩ := c.three hn
    have x11 := reg 11 (by simp [scratch,hn]) (by decide)
    have x12 := reg 12 (by simp [scratch,hn]) (by decide)
    simp [regs,put,pointer,hn] at x11 x12 ptr
    have small : s.get 9+3 < M := by omega
    simp [S.get] at x11 x12 ptr small b d
    simp [leave,control,hn,applyOp,withPC,S.base,S.get,S.put,S.ptr,cmp,cond,
      Bank.retrieve,x11,x12,ptr,Nat.mod_eq_of_lt small]
    split <;> constructor <;> try rfl
    all_goals
      constructor <;> simp [S.get,Bank.retrieve,Target.drop,Count.Layout.drop,hn,mid,full,low,
        live,Count.Route.exitPC,d31,d9,dst,x11,x12,ptr,d]
      all_goals try (intro x hx he; exact low x hx he)
      all_goals repeat' constructor
      all_goals try (intro x hx he; exact low x hx he)
      all_goals first | omega | (congr 1;omega) |
        (split <;> first | rfl | omega)
  · obtain ⟨a,b,d⟩ := c.five hn
    have x10 := reg 10 (by simp [scratch,hn]) (by decide)
    have x11 := reg 11 (by simp [scratch,hn]) (by decide)
    have x12 := reg 12 (by simp [scratch,hn]) (by decide)
    simp [regs,hn,a,b] at x10 x11 x12
    have diff := counter (s.get 12) l.len 5 d (by omega) (by omega)
    have small : minus ((s.get 12+l.len)%M) 5 < M := Nat.mod_lt _ (by decide)
    simp [S.get] at x10 x11 x12 diff small d
    simp [leave,control,latchOps,hn,applyOp,withPC,S.base,S.get,S.put,S.ptr,cmp,cond,
      Bank.retrieve,x10,x11,x12,Nat.mod_eq_of_lt small,Nat.mod_add_mod]
    split <;> constructor <;> try rfl
    all_goals
      constructor <;> simp [S.get,Bank.retrieve,Target.drop,Count.Layout.drop,hn,mid,full,low,
        live,Count.Route.exitPC,d31,d10,d11,dst,x12,d,diff.1]
      all_goals try (intro x hx he; exact low x hx he)
      all_goals first | (congr 1; omega) | (split <;> first | rfl | omega)
end A64.ISA.Scatter
