import A64Loops
namespace A64.ISA

/-- The reload block only observes these ten saved words and two live
    registers. All other registers and all other memory may differ. -/
structure SavedFrame (s t : S) : Prop where
  sp : t.sp = (gate s).sp
  keep : ∀ i, 27 ≤ i → i ≤ 28 → t.get i = s.get i
  cells : ∀ a, s.sp-80 ≤ a → a < s.sp → t.ram.get a = (gate s).ram.get a

theorem gate_base (s : S) (space : 80 ≤ s.sp) (small : s.sp < M) :
    (gate s).sp = s.sp-80 := by
  rw [gate_sp,show s.sp+(M-80) = s.sp-80+M by unfold M at *;omega,
    Nat.add_mod_right,Nat.mod_mod,Nat.mod_eq_of_lt (by omega)]

theorem reload_same (t u : S) (base : Nat) (ts : t.sp = base) (us : u.sp = base)
    (small : base+80 < M) (cells : ∀ a, base ≤ a → a < base+80 → t.ram.get a = u.ram.get a)
    (same : ∀ j, 27 ≤ j → j ≤ 28 → t.get j = u.get j) :
    ∀ i, 19 ≤ i → i ≤ 30 → (pop t).get i = (pop u).get i := by
  have read (i : Nat) (hi : i < 80) : t.read (base+i) = u.read (base+i) := by
    rw [S.read,S.read,Nat.mod_eq_of_lt (by omega : base+i < M)]
    exact cells _ (by omega) (by omega)
  have zero : t.read (base) = u.read (base) := read 0 (by decide)
  have norm (i : Nat) (hi : i < 80) : (base+i)%M = base+i := Nat.mod_eq_of_lt (by omega)
  intro i lo hi
  have keep (a : 27 ≤ i) (b : i ≤ 28) : t.x.get i = u.x.get i := by
    simpa [S.get,show i ≠ 31 by omega] using same i a b
  simp only [S.get,pop_x,reloadX,ts,us,norm 16 (by decide),norm 32 (by decide),
    norm 48 (by decide),norm 64 (by decide),Nat.add_assoc,Nat.reduceAdd,zero,read 8 (by decide),
    read 16 (by decide),read 24 (by decide),read 32 (by decide),read 40 (by decide),
    read 48 (by decide),read 56 (by decide),read 64 (by decide),read 72 (by decide),Bank.retrieve]
  rcases (show i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨
      i = 29 ∨ i = 30 ∨ (27 ≤ i ∧ i ≤ 28) by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|h
  all_goals first | rfl | rw [keep h.1 h.2]

theorem SavedFrame.restore {s t : S} (h : SavedFrame s t) (space : 80 ≤ s.sp)
    (small : s.sp < M) (bounded : ∀ i, s.get i < M) :
    (pop t).sp = s.sp ∧ ∀ i, 19 ≤ i → i ≤ 30 → (pop t).get i = s.get i := by
  obtain ⟨sp,regs⟩ := stack_roundtrip s (s.sp-80) (by omega) small bounded
  constructor
  · rw [← sp,pop_sp,h.sp,pop_sp]
  have base := gate_base s space small
  intro i lo hi
  refine Eq.trans (reload_same t (gate s) _ (h.sp.trans base) base (by omega) ?_ ?_ i lo hi) (regs i)
  · exact fun a ha hb => h.cells a ha (by omega)
  · intro j a b
    rw [h.keep j a b];rfl

theorem pop_arg (s : S) : (pop s).get 0 = s.get 0 := by
  simp [S.get,pop_x,reloadX,Bank.retrieve]
end A64.ISA
