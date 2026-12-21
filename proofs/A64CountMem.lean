import A64Budget
namespace A64.ISA.Count
open A64.Data Radix

/-- Addresses in the source are relative to the current group. The span
    includes all remaining groups, so a store preserves future reads. -/
structure Layout where
  src : Nat
  hist : Nat
  len : Nat
  bins : Nat
  original : Bank
  bound : src + len*8 < M
  endH : hist + bins*8 < M
  sep : src + len*8 ≤ hist ∨ hist + bins*8 ≤ src

structure View (l : Layout) (xs h : Buffer) (b : Bank) : Prop where
  keys : ∀ i, i < l.len → b.get (l.src+i*8) = xs i
  bins : ∀ i, i < l.bins → b.get (l.hist+i*8) = h i
  words : ∀ i, i < l.bins → h i < M
  frame : ∀ a, a < l.hist ∨ l.hist+l.bins*8 ≤ a → b.get a = l.original.get a

theorem View.write {l : Layout} {xs h : Buffer} {b : Bank} (v : View l xs h b)
    (i val : Nat) (hi : i < l.bins) (small : val < M) :
    View l xs (put h i val) (b.insert (l.hist+i*8) val) := by
  constructor
  · intro j hj
    have := l.sep
    rw [Bank.retrieve,if_neg (by omega : l.hist+i*8 ≠ l.src+j*8),v.keys j hj]
  · intro j hj
    rw [Bank.retrieve,v.bins j hj]
    simp [put,eq_comm]; split <;> split <;> first | rfl | omega
  · intro j hj; unfold put; split; exact small; exact v.words j hj
  · intro a ha; rw [Bank.retrieve,if_neg (by omega : l.hist+i*8 ≠ a),v.frame a ha]

def bias (n : Nat) := if n = 6 then 24 else 16

/-- Data registers x10..x17 for tails, x13..x17 for unrolled groups. -/
def scratch (n i : Nat) := (if n = 1 then 10 else 13) ≤ i ∧ i ≤ 17
instance (n i : Nat) : Decidable (scratch n i) := by unfold scratch; infer_instance

structure Match (l : Layout) (xs : Buffer) (mask : Word) (n : Nat)
    (init : Buffer) (ptr : Nat) (s : S) (f : Frame) : Prop where
  mem : View l xs f.2.1 s.ram
  regs : ∀ i, scratch n i → s.get i = f.1 i
  small : ∀ i, scratch n i → f.1 i < M
  keep : ∀ i, ¬ scratch n i → i ≠ 9 → s.get i = init i
  post : s.get 9 = ptr
  live : s.trap = false

structure Setup (l : Layout) (xs : Buffer) (mask : Word) (n : Nat) (init : Buffer) : Prop where
  enough : n ≤ l.len
  words : ∀ i, i < l.len → xs i < M
  base : init 21 = l.hist
  full : init 23 = mask.toNat
  low : init 26 = mask.toNat % 2^32
  pair : n ≠ 1 → n ≠ 3 → init 11 = l.src + bias n

variable {l : Layout} {xs : Buffer} {m : Word} {n : Nat} {r : Buffer}
    {p : Nat} {s : S} {f : Frame}

theorem Match.reg (h : Match l xs m n r p s f) (d x : Nat)
    (hd : scratch n d) (hx : x < M) :
    Match l xs m n r p (s.put d x) (put f.1 d x,f.2) := by
  have ne : d ≠ 31 := by unfold scratch at hd; omega
  simp only [S.put,if_neg ne,Nat.mod_eq_of_lt hx]
  refine ⟨h.mem,?_,?_,?_,?_,h.live⟩
  · intro i hi
    have := h.regs i hi
    have ni : i ≠ 31 := by unfold scratch at hi; omega
    simp [S.get,ni] at this
    simp [S.get,ni,Bank.retrieve,put,this,eq_comm]
  · intro i hi
    simp only [put]
    split; exact hx; exact h.small i hi
  · intro i hi ni
    have nd : d ≠ i := by intro e; exact hi (e ▸ hd)
    simpa [S.get,Bank.retrieve,nd] using h.keep i hi ni
  · have nd : d ≠ 9 := by unfold scratch at hd; split at hd <;> omega
    simpa [S.get,Bank.retrieve,nd] using h.post

theorem Match.advance (h : Match l xs m n r p s f) (x : Nat) (hx : x < M) :
    Match l xs m n r x (s.ptr 9 x) f := by
  simp only [S.ptr,S.put,show (9 = 31) = False by decide, if_false,Nat.mod_eq_of_lt hx]
  refine ⟨h.mem,?_,h.small,?_,?_,h.live⟩
  · intro i hi
    have nd : 9 ≠ i := by unfold scratch at hi; split at hi <;> omega
    simpa [S.get,Bank.retrieve,nd] using h.regs i hi
  · intro i hi ni
    simpa [S.get,Bank.retrieve,Ne.symm ni] using h.keep i hi ni
  · simp [S.get,Bank.retrieve]

theorem Match.pc (h : Match l xs m n r p s f) (a : Nat) :
    Match l xs m n r p {s with pc := a} f :=
  ⟨h.mem,h.regs,h.small,h.keep,h.post,h.live⟩

theorem Match.key (h : Match l xs m n r p s f) (i : Nat) (hi : i < l.len) :
    s.read (l.src+i*8) = xs i := by
  have := l.bound
  rw [S.read,Nat.mod_eq_of_lt (by omega),h.mem.keys _ hi]

theorem Match.hist (h : Match l xs m n r p s f) (i : Nat) (hi : i < l.bins) :
    s.read (l.hist+i*8) = f.2.1 i := by
  have := l.endH
  rw [S.read,Nat.mod_eq_of_lt (by omega),h.mem.bins _ hi]

theorem Match.store (h : Match l xs m n r p s f) (i x : Nat) (hi : i < l.bins) (hx : x < M) :
    Match l xs m n r p (s.write (l.hist+i*8) x) (f.1,put f.2.1 i x,f.2.2) := by
  have := l.endH
  unfold S.write
  rw [Nat.mod_eq_of_lt (by omega : l.hist+i*8 < M)]
  exact ⟨h.mem.write _ _ hi hx,h.regs,h.small,h.keep,h.post,h.live⟩
end A64.ISA.Count
