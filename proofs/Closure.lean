import Scatter

namespace Closure

/-- The nonempty search window retains ceil(size/2) keys on both branches.
    For odd sizes the two candidate windows overlap at the midpoint. -/
def search (key : Nat) : Nat → List Nat → Bool
  | 0, _ => false
  | fuel+1, xs =>
    if h : xs.length < 2 then xs.head? == some key
    else
      let half := xs.length / 2
      let mid := xs[half]'(by dsimp [half]; omega)
      if mid ≤ key then search key fuel (xs.drop half)
      else search key fuel (xs.take (xs.length - half))

theorem search_iff (key fuel : Nat) (xs : List Nat)
    (sorted : Radix.Ordered id xs) (bound : xs.length ≤ fuel) :
    search key fuel xs = true ↔ key ∈ xs := by
  induction fuel generalizing xs with
  | zero =>
    have : xs = [] := by simp_all
    simp [this, search]
  | succ fuel ih =>
    rw [search]
    split
    · match xs with
      | [] => simp
      | [x] => simp; exact eq_comm
      | _ :: _ :: _ => simp_all; omega
    · rename_i large
      let m := xs.length / 2
      have hm : m < xs.length := by dsimp [m]; omega
      have order := List.pairwise_iff_getElem.mp sorted
      dsimp only
      split
      · rename_i right
        rw [ih _ (List.Pairwise.drop sorted) (by simp; omega)]
        refine ⟨List.mem_of_mem_drop, ?_⟩
        intro member
        obtain ⟨j, hj, eq⟩ := List.mem_iff_getElem.mp member
        by_cases before : j < m
        · have le : xs[j] ≤ xs[m] := order j m hj hm before
          have same : xs[m] = key := Nat.le_antisymm right (eq ▸ le)
          exact List.mem_iff_getElem.mpr ⟨0, by simp; omega, by simpa [m] using same⟩
        · refine List.mem_iff_getElem.mpr ⟨j-m, by simp; dsimp [m] at *; omega, ?_⟩
          rw [List.getElem_drop]
          simpa [show xs.length / 2 + (j-m) = j by dsimp [m] at *; omega] using eq
      · rename_i left
        rw [ih _ (List.Pairwise.take sorted) (by simp; omega)]
        refine ⟨List.mem_of_mem_take, ?_⟩
        intro member
        obtain ⟨j, hj, eq⟩ := List.mem_iff_getElem.mp member
        have before : j < m := by
          apply Nat.lt_of_not_ge; intro h
          have le : xs[m] ≤ xs[j] := by
            rcases Nat.eq_or_lt_of_le h with e | lt
            · simp [e]
            · exact order m j hm hj lt
          exact left (eq ▸ le)
        exact List.mem_iff_getElem.mpr ⟨j, by simp; dsimp [m] at *; omega, by simpa using eq⟩

def distinct : List Nat → Bool
  | [] | [_] => true
  | a::b::tail => a != b && distinct (b::tail)

theorem distinct_iff (xs : List Nat) (sorted : Radix.Ordered id xs) :
    distinct xs = true ↔ xs.Nodup := by
  induction xs with
  | nil => simp [distinct]
  | cons a xs ih =>
    cases xs with
    | nil => simp [distinct]
    | cons b tail =>
      obtain ⟨first, rest⟩ := List.pairwise_cons.mp sorted
      have next := (List.pairwise_cons.mp rest).1
      simp only [distinct, Bool.and_eq_true, bne_iff_ne, ih rest, List.nodup_cons]
      have ab : a ≤ b := first b (by simp)
      have aux : a ≠ b → a ∉ tail := by
        intro ne mem
        have ba : b ≤ a := next a mem
        omega
      simp only [List.mem_cons, not_or]
      exact ⟨fun h => ⟨⟨h.1, aux h.1⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

abbrev Triangle := Fin (2^32) × Fin (2^32) × Fin (2^32)

def edges (tris : List Triangle) : List Nat :=
  tris.flatMap fun (a,b,c) =>
    [a.val * 2^32 + b.val, b.val * 2^32 + c.val, c.val * 2^32 + a.val]

def flip (e : Nat) := e % 2^32 * 2^32 + e / 2^32

def inRange (n : Nat) (t : Triangle) : Prop :=
  t.1.val < n ∧ t.2.1.val < n ∧ t.2.2.val < n

def Closed (n : Nat) (tris : List Triangle) : Prop :=
  (∀ t ∈ tris, inRange n t) ∧ (edges tris).Nodup ∧
  ∀ e ∈ edges tris, flip e ∈ edges tris ∧ flip e ≠ e

def validate (keys : List Nat) : Bool :=
  distinct keys && keys.all fun e => flip e != e && search (flip e) keys.length keys

theorem validate_iff (keys xs : List Nat) (perm : keys.Perm xs)
    (sorted : Radix.Ordered id keys) :
    validate keys = true ↔ xs.Nodup ∧ ∀ e ∈ xs, flip e ∈ xs ∧ flip e ≠ e := by
  simp only [validate, Bool.and_eq_true, distinct_iff _ sorted, perm.nodup_iff, List.all_eq_true,
    bne_iff_ne, search_iff _ _ keys sorted (Nat.le_refl _), perm.mem_iff]
  simp [and_comm]

def isClosed (scratch : Nat → Radix.Buffer) (n : Nat) (tris : List Triangle) : Bool :=
  (tris.all fun t => decide (t.1.val < n ∧ t.2.1.val < n ∧ t.2.2.val < n)) &&
    validate (Radix.runtimeSort (edges tris) scratch)

theorem isClosed_iff (scratch : Nat → Radix.Buffer) (n : Nat) (tris : List Triangle) :
    isClosed scratch n tris = true ↔ Closed n tris := by
  have bounded : ∀ x ∈ edges tris, x < 2^64 := by
    intro x hx
    obtain ⟨⟨a,b,c⟩, _, h⟩ := List.mem_flatMap.mp hx
    simp at h
    omega
  obtain ⟨perm, ordered⟩ := Radix.runtime_correct _ scratch bounded
  simp only [isClosed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    validate_iff _ _ perm ordered, Closed, inRange]

theorem checked_closure (scratch : Nat → Radix.Buffer) (n : Nat) (tris : List Triangle)
    (capacity : tris.length ≤ (2^63-1)/24) :
    Radix.SortBounds (edges tris) scratch ∧
    (isClosed scratch n tris = true ↔ Closed n tris) := by
  have len : (edges tris).length = 3 * tris.length := by
    clear capacity
    induction tris with
    | nil => rfl
    | cons t ts ih =>
      simp only [edges, List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil] at ih ⊢
      omega
  exact ⟨Radix.runtime_bounds _ _ (by omega), isClosed_iff _ _ _⟩

end Closure
