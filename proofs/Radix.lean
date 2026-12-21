import Std

/- Stable radix passes over lists. The output of each bucket is the subsequence
   of its input with that digit, in encounter order. -/
namespace Radix

def buckets (digit : Nat → Nat) (xs : List Nat) : Nat → List Nat
  | 0 => []
  | n+1 => buckets digit xs n ++ xs.filter (fun x => digit x == n)

theorem split (p q r : Nat → Bool) (xs : List Nat)
    (hp : ∀ x, p x = (q x || r x)) (hd : ∀ x, q x = true → r x = false) :
    (xs.filter q ++ xs.filter r).Perm (xs.filter p) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : q x with
    | true =>
      simp only [List.filter_cons, hp, h, hd x h, Bool.true_or, if_true,
        Bool.false_eq_true, if_false, List.cons_append]
      exact ih.cons x
    | false =>
      cases k : r x with
      | false => simpa [List.filter_cons, hp, h, k] using ih
      | true =>
        simp only [List.filter_cons, hp, h, k, Bool.false_or, Bool.false_eq_true, if_false, if_true]
        exact List.perm_middle.trans (ih.cons x)

theorem bucket_perm (d : Nat → Nat) (xs : List Nat) (n : Nat) :
    (buckets d xs n).Perm (xs.filter fun x => decide (d x < n)) := by
  induction n with
  | zero => simp [buckets]
  | succ n ih =>
    apply (ih.append_right _).trans
    apply split
    · intro x
      apply Bool.eq_iff_iff.mpr; simp
      omega
    · intro x h
      simp at h ⊢
      omega

def Ordered (key : Nat → Nat) (xs : List Nat) :=
  xs.Pairwise (fun x y => key x ≤ key y)

theorem bucket_order (d k : Nat → Nat) (base : Nat) (xs : List Nat)
    (hs : Ordered k xs) (hb : ∀ x, k x < base) (n : Nat) :
    Ordered (fun x => base * d x + k x) (buckets d xs n) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    unfold Ordered
    rw [buckets, List.pairwise_append]
    refine ⟨ih, ?_, ?_⟩
    · apply (List.Pairwise.filter _ hs).imp_of_mem
      intro a b ha hb' h
      have ea : d a = n := by simpa using (List.mem_filter.mp ha).2
      have eb : d b = n := by simpa using (List.mem_filter.mp hb').2
      simp [ea, eb, h]
    · intro a ha b hb'
      have ea : d a < n := by
        simpa using (List.mem_filter.mp ((bucket_perm d xs n).mem_iff.mp ha)).2
      have eb : d b = n := by simpa using (List.mem_filter.mp hb').2
      have h := Nat.mul_le_mul_left base (show d a + 1 ≤ d b by omega)
      rw [Nat.mul_succ] at h
      have := hb a
      dsimp only
      omega

def passes (key : Nat → Nat) (radix : Nat) (xs : List Nat) : Nat → List Nat
  | 0 => xs
  | i+1 => buckets (fun x => key x / radix^i % radix) (passes key radix xs i) radix

theorem passes_perm (key : Nat → Nat) (r : Nat) (hr : 0 < r) (xs : List Nat) (i : Nat) :
    (passes key r xs i).Perm xs := by
  induction i with
  | zero => exact List.Perm.refl _
  | succ i ih =>
    rw [passes]
    apply (bucket_perm _ _ _).trans
    rw [List.filter_eq_self.mpr (by intro x _; exact decide_eq_true (Nat.mod_lt _ hr))]
    exact ih

theorem passes_order (key : Nat → Nat) (r : Nat) (hr : 0 < r) (xs : List Nat) (i : Nat) :
    Ordered (fun x => key x % r^i) (passes key r xs i) := by
  induction i with
  | zero =>
    simp [Ordered, passes, List.pairwise_iff_getElem, Nat.mod_one]
  | succ i ih =>
    rw [passes, Nat.pow_succ]
    have h := bucket_order (fun x => key x / r^i % r) (fun x => key x % r^i)
      (r^i) _ ih (fun _ => Nat.mod_lt _ (Nat.pow_pos hr)) r
    apply List.Pairwise.imp _ h
    intro a b hab
    dsimp only at hab ⊢
    rw [Nat.mod_mul, Nat.mod_mul]
    omega


abbrev Word := BitVec 64

def measure : List Nat → Word × Word
  | [] => (0, -1)
  | x::xs =>
    let (u,c) := measure xs
    let w := BitVec.ofNat 64 x
    (u ||| w, c &&& w)

theorem measured (x : Nat) (xs : List Nat) (mem : x ∈ xs) :
    let w := BitVec.ofNat 64 x
    let (u,c) := measure xs
    (w &&& u) = w ∧ (w &&& c) = c := by
  induction xs with
  | nil => simp at mem
  | cons a xs ih =>
    simp only [measure]
    cases h : measure xs with
    | mk u c =>
      rcases List.mem_cons.mp mem with rfl | tail
      · constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i _ <;>
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] <;> cases (BitVec.ofNat 64 x).getLsbD i <;> simp
      · specialize ih tail
        rw [h] at ih
        dsimp only at *
        constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i _
        all_goals
          have hu := congrArg (fun w : Word => w.getLsbD i) ih.1
          have hc := congrArg (fun w : Word => w.getLsbD i) ih.2
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] at hu hc ⊢
          cases hx : (BitVec.ofNat 64 x).getLsbD i <;> simp [hx] at hu hc ⊢ <;> simp_all

def denseKey (xs : List Nat) (x : Nat) : Nat :=
  ((BitVec.ofNat 64 x) &&& ((measure xs).1 ^^^ (measure xs).2)).toNat

theorem clear_common (a c : Nat) (h : a &&& c = c) : (a ^^^ c) + c = a := by
  induction a using Nat.strongRecOn generalizing c with
  | ind a ih =>
    by_cases zero : a = 0
    · subst a
      simp at h
      simp [← h]
    have hh := congrArg (fun x : Nat => x >>> 1) h
    dsimp only at hh
    rw [Nat.shiftRight_and_distrib] at hh
    simp only [Nat.shiftRight_eq_div_pow, Nat.pow_one] at hh
    have high := ih (a/2) (by omega) (c/2) hh
    have shift := Nat.shiftRight_xor_distrib (a := a) (b := c) (i := 1)
    simp only [Nat.shiftRight_eq_div_pow, Nat.pow_one] at shift
    have low := Nat.and_mod_two_eq_one (a := a) (b := c)
    rw [h] at low
    have bit := Nat.xor_mod_two_eq_one (a := a) (b := c)
    omega

theorem masked_value (a u c : Word) (ha : a &&& u = a ∧ a &&& c = c) :
    (a &&& (u ^^^ c)).toNat + c.toNat = a.toNat := by
  have v := congrArg BitVec.toNat ha.1
  have w := congrArg BitVec.toNat ha.2
  simp only [BitVec.toNat_and] at v w
  rw [BitVec.toNat_and, BitVec.toNat_xor, Nat.and_xor_distrib_left, v, w]
  exact clear_common _ _ w

theorem mask_order (a b u c : Word) (ha : a &&& u = a ∧ a &&& c = c)
    (hb : b &&& u = b ∧ b &&& c = c)
    (hle : (a &&& (u ^^^ c)) ≤ (b &&& (u ^^^ c))) : a ≤ b := by
  change a.toNat ≤ b.toNat
  rw [← masked_value _ _ _ ha, ← masked_value _ _ _ hb]
  exact Nat.add_le_add_right hle _

def dense (xs : List Nat) : Bool :=
  let mask := ((measure xs).1 ^^^ (measure xs).2).toNat
  let bins := max (mask % 2^32) (mask / 2^32)
  decide (bins < 65536 ∧ bins < xs.length)

def sort (compact : Bool) (xs : List Nat) :=
  if compact then passes (denseKey xs) (2^32) xs 2 else passes id (2^11) xs 6

theorem sort_correct (compact : Bool) (xs : List Nat) (bounded : ∀ x ∈ xs, x < 2^64) :
    (sort compact xs).Perm xs ∧ Ordered id (sort compact xs) := by
  unfold sort
  split
  · have perm := passes_perm (denseKey xs) (2^32) (by decide) xs 2
    refine ⟨perm, ?_⟩
    apply List.Pairwise.imp_of_mem _ (passes_order (denseKey xs) (2^32) (by decide) xs 2)
    intro a b ha hb le
    have ma := perm.mem_iff.mp ha
    have mb := perm.mem_iff.mp hb
    have small (x : Nat) : denseKey xs x < (2^32)^2 := BitVec.isLt _
    dsimp only at le
    rw [Nat.mod_eq_of_lt (small a), Nat.mod_eq_of_lt (small b)] at le
    have h := mask_order (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)
      (measure xs).1 (measure xs).2 (measured a xs ma) (measured b xs mb) le
    change (BitVec.ofNat 64 a).toNat ≤ (BitVec.ofNat 64 b).toNat at h
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (bounded a ma),
      Nat.mod_eq_of_lt (bounded b mb)] using h
  · have perm := passes_perm id (2^11) (by decide) xs 6
    refine ⟨perm, ?_⟩
    apply List.Pairwise.imp_of_mem _ (passes_order id (2^11) (by decide) xs 6)
    intro a b ha hb le
    have small (x : Nat) (hx : x ∈ xs) : x < (2^11)^6 :=
      Nat.lt_trans (bounded x hx) (by decide)
    simpa only [id, Nat.mod_eq_of_lt (small a (perm.mem_iff.mp ha)),
      Nat.mod_eq_of_lt (small b (perm.mem_iff.mp hb))] using le

end Radix
