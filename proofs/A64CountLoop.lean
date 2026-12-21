import A64CountGroup
namespace A64.ISA.Count
open A64.Data Radix

structure Route where
  pc : Nat
  n : Nat
  stage : Nat
  data : List Ins
  ops : List Op

def latchOps (n : Nat) : List Op :=
  if n = 1 then [.sub 8 8 1 true true]
  else [.sub 10 10 n true false,.addImm 11 11 (8*n),.sub 31 12 10 false true]

def Route.exitPC (r : Route) := (bump r.pc r.ops.length+4)%M

def Route.Valid (p : Program) (r : Route) :=
  r.pc < M ∧ (r.n = 1 ∨ r.n = 5 ∨ r.n = 6) ∧
  block p (r.ops.length+1) r.pc = some (r.ops ++ [.test r.pc 1]) ∧
  padded r.ops = r.data.map (lower r.n) ++ latchOps r.n ∧
  r.data.all (legal r.n) = true ∧ postOk (decide (r.n = 1)) r.data = true ∧
  r.data.any post = decide (r.n = 1) ∧
  Correct r.stage r.n false r.data ∧ logCorrect r.stage r.n r.data

def finish (r : Route) (s : S) : S :=
  applyOp (withPC ((latchOps r.n).foldl applyOp s) (bump r.pc r.ops.length)) (.test r.pc 1)

theorem block_eq (p : Program) (r : Route) (v : r.Valid p) (s : S)
    (start : s.pc = r.pc) (live : s.trap = false) :
    steps p (r.ops.length+1) s =
      some (finish r ((r.data.map (lower r.n)).foldl applyOp s)) := by
  obtain ⟨small,_,raw,eq,ok,_⟩ := v
  rw [← start] at raw
  have sim := simulate p _ s _ live raw
  have pads := pad_general r.ops s s.pc (by omega) (by
    intro op mem u a
    by_cases e : op = .nop
    · subst op; rfl
    have hh : op ∈ padded r.ops := List.mem_filter.mpr ⟨mem,by simp [e]⟩
    rw [eq,List.mem_append] at hh
    rcases hh with h|h
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      exact pc_free i _ _ _ (List.all_eq_true.mp ok i hi)
    · unfold latchOps at h
      split at h
      · simp at h; subst op; rfl
      · simp at h; rcases h with h|h|h <;> subst op <;> rfl)
  rw [eq,List.foldl_append] at pads
  change r.ops.foldl applyOp s = _ at pads
  rw [List.length_append,List.foldl_append,pads,start] at sim
  exact sim

def Layout.drop (l : Layout) (n : Nat) (fits : n ≤ l.len) : Layout :=
  ⟨l.src+n*8,l.hist,l.len-n,l.bins,l.original,by have := l.bound; omega,l.endH,
    by have := l.sep; omega⟩

structure Cursor (r : Route) (l : Layout) (m : Word) (s : S) : Prop where
  pc : s.pc = if l.len = 0 then r.exitPC else r.pc
  live : s.trap = false
  base : s.get 21 = l.hist
  full : s.get 23 = m.toNat
  low : r.data.any usesLow = true → s.get 26 = m.toNat % 2^32
  tail : r.n = 1 → s.get 8 = l.len ∧ s.get 9 = l.src
  bulk : r.n ≠ 1 → s.get 11 = (l.src+bias r.n)%M ∧
    s.get 10 = (s.get 12 + l.len)%M ∧ s.get 12 < M

theorem Cursor.setup {r : Route} {l : Layout} {m : Word} {s : S} (cur : Cursor r l m s)
    (width : r.n = 1 ∨ r.n = 5 ∨ r.n = 6) (len : r.n ≤ l.len)
    (xs : Buffer) (words : ∀ i, i < l.len → xs i < M) :
    Setup l xs m r.n s.get := by
  refine ⟨len,words,cur.base,cur.full,fun hn _ => ?_⟩
  have := l.bound
  rw [(cur.bulk hn).1,Nat.mod_eq_of_lt (by unfold bias; split <;> omega)]

theorem counter (x k n : Nat) (hx : x < M) (hk : k < M) (hn : n ≤ k) :
    minus ((x+k)%M) n = (x+(k-n))%M ∧
    (x = minus ((x+k)%M) n ↔ k = n) := by
  unfold minus M at *
  omega

set_option maxHeartbeats 800000 in
theorem latch (r : Route) (l : Layout) (m : Word) (s u : S) (c : Cursor r l m s)
    (len : r.n ≤ l.len) (f : Frame) (xs : Buffer)
    (h : Match l xs m r.n s.get (if r.n = 1 then l.src+8 else s.get 9) u f) :
    Cursor r (l.drop r.n len) m (finish r u) ∧ (finish r u).ram = u.ram := by
  have mid := (h.keep 21 (by unfold scratch; omega) (by decide)).trans c.base
  have full := (h.keep 23 (by unfold scratch; omega) (by decide)).trans c.full
  have low (e : r.data.any usesLow = true) := (h.keep 26 (by unfold scratch; omega) (by decide)).trans (c.low e)
  have live := h.live
  have ptr := h.post
  have cap := l.bound
  have k8 := h.keep 8 (by unfold scratch; split <;> omega) (by decide)
  by_cases hn : r.n = 1
  · rw [(c.tail hn).1] at k8
    simp [S.get,hn] at mid full low ptr k8
    have diff : minus l.len 1 = l.len-1 := by unfold minus M at *; omega
    have small : l.len-1 < M := by omega
    simp [finish,latchOps,hn,applyOp,withPC,S.base,S.get,S.put,cmp,cond,k8,diff,
      Nat.mod_eq_of_lt small]
    split <;> constructor <;> try rfl
    all_goals
      constructor <;> simp [S.get,Bank.retrieve,Layout.drop,hn,mid,full,low,live,ptr,Route.exitPC]
      all_goals try (intro x hx he; exact low x hx he)
      all_goals split <;> first | rfl | omega
  · obtain ⟨a,b,d⟩ := c.bulk hn
    have x10 := (h.keep 10 (by simp [scratch,hn]) (by decide)).trans b
    have x11 := (h.keep 11 (by simp [scratch,hn]) (by decide)).trans a
    have x12 := h.keep 12 (by simp [scratch,hn]) (by decide)
    have diff := counter (s.get 12) l.len r.n d (by omega) len
    have small : minus ((s.get 12+l.len)%M) r.n < M := Nat.mod_lt _ (by decide)
    simp [S.get] at mid full low x10 x11 x12 diff small d
    simp [finish,latchOps,hn,applyOp,withPC,S.base,S.get,S.put,S.ptr,cmp,cond,
      Bank.retrieve,x10,x11,x12,Nat.mod_eq_of_lt small,Nat.mod_add_mod]
    split <;> constructor <;> try rfl
    all_goals
      constructor <;> simp [S.get,Bank.retrieve,Layout.drop,hn,mid,full,low,live,Route.exitPC,
        x12,d,diff.1]
      all_goals try (intro x hx he; exact low x hx he)
      all_goals first | (congr 1; omega) | (split <;> first | rfl | omega)
end A64.ISA.Count
