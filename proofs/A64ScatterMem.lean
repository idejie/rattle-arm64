import A64CountBudget

namespace A64.ISA.Scatter
open Count A64.Data Radix

/-- The destination stays fixed while the source span shrinks. -/
structure Target (l : Count.Layout) where
  dst : Nat
  len : Nat
  aligned : dst%8 = 0 ∧ l.src%8 = 0 ∧ l.hist%8 = 0
  bound : dst + len*8 < M
  src : l.src + l.len*8 ≤ dst ∨ dst + len*8 ≤ l.src
  hist : l.hist + l.bins*8 ≤ dst ∨ dst + len*8 ≤ l.hist

variable {l : Count.Layout}

def Target.drop (z : Target l) (n : Nat) (h : n ≤ l.len) : Target (l.drop n h) :=
  ⟨z.dst,z.len,by simpa [Count.Layout.drop,Nat.add_mod] using z.aligned,z.bound,by simp only [Count.Layout.drop]; have := z.src; omega,z.hist⟩

def outside (z : Target l) (a : Nat) :=
  (a < l.hist ∨ l.hist+l.bins*8 ≤ a) ∧ (a < z.dst ∨ z.dst+z.len*8 ≤ a)

structure Output (z : Target l) (dst : Buffer) (ram : Bank) : Prop where
  cells : ∀ i, i < z.len → ram.get (z.dst+i*8) = dst i
  frame : ∀ a, outside z a → ram.get a = l.original.get a

/-- Rebase the count memory relation at each instruction. Output.frame
    separately relates all protected addresses to the original memory. -/
def snapshot (l : Count.Layout) (b : Bank) := {l with original := b}

structure Link (z : Target l) (xs : Buffer) (m : Word) (n : Nat)
    (r : Buffer) (ptr : Nat) (s : S) (f : Frame) : Prop where
  core : Match (snapshot l s.ram) xs m n r ptr s f
  out : Output z f.2.2 s.ram

variable {z : Target l} {xs : Buffer} {m : Word} {n : Nat} {r : Buffer}
    {ptr : Nat} {s : S} {f : Frame}

theorem rebase {b : Bank} (h : Match (snapshot l b) xs m n r ptr s f) :
    Match (snapshot l s.ram) xs m n r ptr s f :=
  ⟨⟨h.mem.keys,h.mem.bins,h.mem.words,fun _ _ => rfl⟩,
    h.regs,h.small,h.keep,h.post,h.live⟩

theorem unchanged {b : Bank} {dst : Buffer} (out : Output z dst b)
    (h : Match (snapshot l b) xs m n r ptr s f) (same : f.2.2 = dst) :
    Link z xs m n r ptr s f := by
  refine ⟨rebase h,?_,?_⟩
  · intro i hi
    have sep := z.hist
    exact (h.mem.frame _ (by simp only [snapshot]; omega)).trans (same.symm ▸ out.cells i hi)
  · intro a ha; exact (h.mem.frame a ha.1).trans (out.frame a ha)

theorem store (link : Link z xs m n r ptr s f) (i : Nat) (hi : i < z.len) (x : Nat) :
    Link z xs m n r ptr (s.write (z.dst+i*8) x) (f.1,f.2.1,put f.2.2 i x) := by
  have h := link.core
  have cap := z.bound
  unfold S.write
  rw [Nat.mod_eq_of_lt (by omega : z.dst+i*8 < M)]
  refine ⟨⟨⟨?_,?_,h.mem.words,fun _ _ => rfl⟩,h.regs,h.small,h.keep,h.post,h.live⟩,?_,?_⟩
  · intro j hj
    change j < l.len at hj
    have := z.src
    change (s.ram.insert _ x).get (l.src+j*8) = _
    rw [Bank.retrieve,if_neg (by omega : z.dst+i*8 ≠ l.src+j*8)]
    exact h.mem.keys j hj
  · intro j hj
    change j < l.bins at hj
    have := z.hist
    change (s.ram.insert _ x).get (l.hist+j*8) = _
    rw [Bank.retrieve,if_neg (by omega : z.dst+i*8 ≠ l.hist+j*8)]
    exact h.mem.bins j hj
  · intro j hj
    simp only [Bank.retrieve,link.out.cells j hj,put]
    split <;> split <;> first | rfl | omega
  · intro a ha
    have := ha.2
    rw [Bank.retrieve,if_neg (by omega : z.dst+i*8 ≠ a)]
    exact link.out.frame a ha

/-- The three-key loop uses x12 as a post-indexed pointer. -/
theorem advance12 (h : Match l xs m 3 r ptr s f) (a : Nat) :
    Match l xs m 3 (put r 12 (a%M)) ptr (s.ptr 12 a) f := by
  simp only [S.ptr,S.put,show (12 = 31) = False by decide,if_false]
  refine ⟨h.mem,?_,h.small,?_,?_,h.live⟩
  · intro i hi
    have ne : 12 ≠ i := by simp [scratch] at hi;omega
    simpa [S.get,Bank.retrieve,ne] using h.regs i hi
  · intro i hi ni
    by_cases eq : i = 12
    · subst i; simp [S.get,Bank.retrieve,put]
    · simpa [S.get,Bank.retrieve,put,eq,Ne.symm eq] using h.keep i hi ni
  · simpa [S.get,Bank.retrieve] using h.post

end A64.ISA.Scatter
