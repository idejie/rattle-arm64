import Radix

namespace Radix

abbrev Buffer := Nat → Nat

def put (a : Buffer) (i v : Nat) : Buffer := fun j => if j = i then v else a j

def count (d : Nat → Nat) : List Nat → Buffer
  | [] => fun _ => 0
  | x::xs =>
    let h := count d xs
    put h (d x) (h (d x) + 1)

def scan (h : Buffer) : Nat → Nat
  | 0 => 0
  | i+1 => scan h i + h i

def scatter (d : Nat → Nat) : List Nat → Buffer → Buffer → Buffer
  | [], _, dst => dst
  | x::xs, cursor, dst =>
    let pos := cursor (d x)
    scatter d xs (put cursor (d x) (pos+1)) (put dst pos x)

def group (d : Nat → Nat) (xs : List Nat) (j : Nat) :=
  xs.filter (fun x => d x == j)

theorem count_eq (d : Nat → Nat) (xs : List Nat) (j : Nat) :
    count d xs j = (group d xs j).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases eq : d x = j
    · simp [count, put, group, List.filter_cons, eq, ih]
    · simp [count, put, group, List.filter_cons, eq, Ne.symm eq, ih]

theorem scan_eq (d : Nat → Nat) (xs : List Nat) (j : Nat) :
    scan (count d xs) j = (buckets d xs j).length := by
  induction j with
  | zero => rfl
  | succ j ih => simp [scan, ih, count_eq, buckets, group]

theorem separated (h : Buffer) {i j : Nat} (lt : i < j) :
    scan h i + h i ≤ scan h j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [scan]
    by_cases e : i = j
    · subst i; exact Nat.le_refl _
    · have := ih (by omega); omega

/-- A destination agrees with the input prefix in every bucket already written. -/
def Matches (d : Nat → Nat) (start dst : Buffer) (seen : List Nat) :=
  ∀ j i x, (group d seen j)[i]? = some x → dst (start j + i) = x

/-- A physical loop can stop before the scalar remainder. Previously
    written members of each digit bucket keep their relative positions. -/
theorem scatter_prefix (d : Nat → Nat) (all : List Nat) (todo seen later : List Nat)
    (cursor dst : Buffer) (split : all = seen ++ (todo ++ later))
    (cur : ∀ j, cursor j = scan (count d all) j + count d seen j)
    (ok : Matches d (scan (count d all)) dst seen) :
    Matches d (scan (count d all)) (scatter d todo cursor dst) (seen ++ todo) := by
  induction todo generalizing seen cursor dst with
  | nil =>
    simpa using ok
  | cons x xs ih =>
    rw [scatter]
    rw [show seen ++ x::xs = (seen ++ [x]) ++ xs by simp]
    apply ih (seen ++ [x])
    · simpa using split
    · intro j
      by_cases e : j = d x
      · subst j
        simp [put, cur, count_eq, group, List.filter_append, Nat.add_assoc]
      · simp [put, cur, count_eq, group, List.filter_append, e, Ne.symm e]
    · intro j i y hy
      have bound : count d seen j ≤ count d all j := by
        rw [split, count_eq, count_eq]
        simp [group, List.filter_append]
      have room : count d seen (d x) < count d all (d x) := by
        rw [split, count_eq, count_eq]
        simp [group, List.filter_append, List.filter_cons]
      unfold group at hy
      rw [List.filter_append] at hy
      change (group d seen j ++ List.filter (fun a => d a == j) [x])[i]? = some y at hy
      by_cases prior : i < (group d seen j).length
      · rw [List.getElem?_append_left prior] at hy
        rw [← count_eq] at prior
        have diff : scan (count d all) j + i ≠ cursor (d x) := by
          rw [cur]
          rcases Nat.lt_trichotomy j (d x) with lt | eq | gt
          · have := separated (count d all) lt; omega
          · subst j; omega
          · have := separated (count d all) gt; omega
        exact (if_neg diff).trans (ok j i y hy)
      · rw [List.getElem?_append_right (Nat.le_of_not_lt prior)] at hy
        by_cases e : j = d x
        · subst j
          simp only [List.filter_cons, beq_self_eq_true, if_true, List.filter_nil] at hy
          cases h : i - (group d seen (d x)).length with
          | zero =>
            have eq : i = (group d seen (d x)).length := by omega
            rw [show i - (group d seen (d x)).length = 0 from h] at hy
            simp at hy
            subst y
            simp [put, cur, count_eq, eq]
          | succ n =>
            rw [show i - (group d seen (d x)).length = n+1 from h] at hy
            simp at hy
        · simp [Ne.symm e] at hy

theorem scatter_inv (d : Nat → Nat) (all : List Nat) (todo seen : List Nat)
    (cursor dst : Buffer) (split : all = seen ++ todo)
    (cur : ∀ j, cursor j = scan (count d all) j + count d seen j)
    (ok : Matches d (scan (count d all)) dst seen) :
    Matches d (scan (count d all)) (scatter d todo cursor dst) all := by
  have h := scatter_prefix d all todo seen [] cursor dst (by simpa using split) cur ok
  rw [← split] at h
  exact h

theorem matches_buckets (d : Nat → Nat) (xs : List Nat) (dst : Buffer)
    (ok : Matches d (scan (count d xs)) dst xs) (bins i : Nat)
    (valid : i < (buckets d xs bins).length) :
    (buckets d xs bins)[i]? = some (dst i) := by
  induction bins with
  | zero => simp [buckets] at valid
  | succ n ih =>
    rw [buckets] at valid ⊢
    by_cases lt : i < (buckets d xs n).length
    · rw [List.getElem?_append_left lt]; exact ih lt
    · rw [List.getElem?_append_right (by omega)]
      rw [List.length_append] at valid
      let k := i - (buckets d xs n).length
      have hk : k < (group d xs n).length := by unfold group; dsimp [k]; omega
      have val := ok n k _ (List.getElem?_eq_getElem hk)
      rw [scan_eq, show (buckets d xs n).length + k = i by dsimp [k]; omega] at val
      rw [val]
      exact List.getElem?_eq_getElem hk

def countingPass (d : Nat → Nat) (xs : List Nat) (dst : Buffer) : List Nat :=
  let out := scatter d xs (scan (count d xs)) dst
  List.ofFn (fun i : Fin xs.length => out i.val)

theorem counting_eq (d : Nat → Nat) (xs : List Nat) (dst : Buffer) (bins : Nat)
    (fits : ∀ x ∈ xs, d x < bins) : countingPass d xs dst = buckets d xs bins := by
  have ok := scatter_inv d xs xs [] (scan (count d xs)) dst rfl
    (by intro j; simp [count]) (by intro j i x hx; simp [group] at hx)
  have len := (bucket_perm d xs bins).length_eq
  rw [List.filter_eq_self.mpr (fun x hx => decide_eq_true (fits x hx))] at len
  apply List.ext_getElem (by simp [countingPass, len])
  intro i h1 h2
  have found := matches_buckets d xs _ ok bins i h2
  rw [List.getElem?_eq_getElem h2] at found
  simpa [countingPass] using (Option.some.inj found).symm


/-- The destination starts with arbitrary contents on every pass. -/
def countingPasses (key : Nat → Nat) (r : Nat) (xs : List Nat)
    (scratch : Nat → Buffer) : Nat → List Nat
  | 0 => xs
  | i+1 => countingPass (fun x => key x / r^i % r)
      (countingPasses key r xs scratch i) (scratch i)

theorem countingPasses_eq (key : Nat → Nat) (r : Nat) (xs : List Nat)
    (scratch : Nat → Buffer) (i : Nat) (hr : 0 < r) :
    countingPasses key r xs scratch i = passes key r xs i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [countingPasses, ih, passes]
    exact counting_eq _ _ _ _ (fun _ _ => Nat.mod_lt _ hr)

def runtimeSort (xs : List Nat) (scratch : Nat → Buffer) :=
  if xs.length < 2 then xs
  else if dense xs then countingPasses (denseKey xs) (2^32) xs scratch 2
  else countingPasses id (2^11) xs scratch 6

theorem runtime_correct (xs : List Nat) (scratch : Nat → Buffer)
    (bounded : ∀ x ∈ xs, x < 2^64) :
    (runtimeSort xs scratch).Perm xs ∧ Ordered id (runtimeSort xs scratch) := by
  unfold runtimeSort
  split
  · rename_i small
    refine ⟨List.Perm.refl _, ?_⟩
    rw [Ordered, List.pairwise_iff_getElem]
    intro i j hi hj lt
    omega
  · rw [countingPasses_eq _ _ _ _ _ (by decide), countingPasses_eq _ _ _ _ _ (by decide)]
    exact sort_correct (dense xs) xs bounded

def maskValue (xs : List Nat) := ((measure xs).1 ^^^ (measure xs).2).toNat

def denseBins (xs : List Nat) :=
  max (maskValue xs % 2^32) (maskValue xs / 2^32) + 1

theorem dense_fits (xs : List Nat) (x : Nat) :
    denseKey xs x % 2^32 < denseBins xs ∧
    denseKey xs x / 2^32 % 2^32 < denseBins xs := by
  have lo := Nat.le_max_left (maskValue xs % 2^32) (maskValue xs / 2^32)
  have hi := Nat.le_max_right (maskValue xs % 2^32) (maskValue xs / 2^32)
  unfold denseBins denseKey
  rw [BitVec.toNat_and]
  change ((BitVec.ofNat 64 x).toNat &&& maskValue xs) % 2^32 < _ ∧
    ((BitVec.ofNat 64 x).toNat &&& maskValue xs) / 2^32 % 2^32 < _
  constructor
  · rw [Nat.and_mod_two_pow]
    exact Nat.lt_succ_of_le (Nat.le_trans Nat.and_le_right lo)
  · apply Nat.lt_succ_of_le
    apply Nat.le_trans (Nat.mod_le _ _)
    apply Nat.le_trans _ hi
    have sub : (BitVec.ofNat 64 x).toNat &&& maskValue xs ≤ maskValue xs := Nat.and_le_right
    omega

/-- Every computed scatter address is a valid output element index. -/
def WritesInBounds (d : Nat → Nat) (len : Nat) : List Nat → Buffer → Prop
  | [], _ => True
  | x::xs, cursor => cursor (d x) < len ∧
      WritesInBounds d len xs (put cursor (d x) (cursor (d x)+1))

theorem scatter_bounds (d : Nat → Nat) (bins : Nat) (xs : List Nat)
    (fits : ∀ x ∈ xs, d x < bins) :
    WritesInBounds d xs.length xs (scan (count d xs)) := by
  suffices aux : ∀ (todo : List Nat) (cursor : Buffer),
      (∀ x ∈ todo, d x < bins) →
      (∀ j, cursor j + count d todo j = scan (count d xs) (j+1)) →
      WritesInBounds d xs.length todo cursor by
    exact aux xs _ fits (by intro j; rfl)
  intro todo
  induction todo with
  | nil => intros; trivial
  | cons x todo ih =>
    intro cursor valid inv
    rw [WritesInBounds]
    constructor
    · have h := inv (d x)
      rw [count, put, if_pos rfl, scan_eq] at h
      have p := (bucket_perm d xs (d x+1)).length_eq
      have lim := List.length_filter_le (fun a => decide (d a < d x+1)) xs
      omega
    · apply ih
      · exact fun a ha => valid a (by simp [ha])
      · intro j
        have h := inv j
        by_cases eq : j = d x
        · subst j
          simp [count, put] at h ⊢
          omega
        · simpa [count, put, eq] using h

/-- Bounds on each pass, using the histogram capacity actually selected by
    the runtime. The scan is exclusive and its final sentinel equals length. -/
def PassBounds (key : Nat → Nat) (r bins steps : Nat) (xs : List Nat)
    (scratch : Nat → Buffer) : Prop :=
  bins * 8 < 2^63 ∧
  ∀ i, i < steps →
    let input := countingPasses key r xs scratch i
    let d := fun x => key x / r^i % r
    let h := count d input
    input.length = xs.length ∧
    (∀ x ∈ input, d x < bins) ∧
    (∀ j, scan h j ≤ xs.length) ∧ scan h bins = xs.length ∧
    WritesInBounds d xs.length input (scan h)

theorem passes_safe (key : Nat → Nat) (r bins steps : Nat) (xs : List Nat)
    (scratch : Nat → Buffer) (hr : 0 < r) (cap : bins * 8 < 2^63)
    (fits : ∀ i, i < steps → ∀ x, key x / r^i % r < bins) :
    PassBounds key r bins steps xs scratch := by
  refine ⟨cap, ?_⟩
  intro i hi
  let input := countingPasses key r xs scratch i
  let d := fun x => key x / r^i % r
  have len : input.length = xs.length := by
    unfold input
    rw [countingPasses_eq _ _ _ _ _ hr]
    exact (passes_perm _ _ hr _ _).length_eq
  have inRange : ∀ x ∈ input, d x < bins := fun x _ => fits i hi x
  refine ⟨len, inRange, ?_, ?_, ?_⟩
  · intro j
    rw [scan_eq, (bucket_perm _ _ j).length_eq]
    exact Nat.le_trans (List.length_filter_le _ input) (Nat.le_of_eq len)
  · rw [scan_eq, (bucket_perm _ _ bins).length_eq,
        List.filter_eq_self.mpr (fun x _ => decide_eq_true (fits i hi x))]
    exact len
  · have ok := scatter_bounds _ _ _ inRange
    rw [len] at ok
    exact ok

def SortBounds (xs : List Nat) (scratch : Nat → Buffer) : Prop :=
  xs.length * 8 < 2^63 ∧
  if xs.length < 2 then True
  else if dense xs then PassBounds (denseKey xs) (2^32) (denseBins xs) 2 xs scratch
  else PassBounds id (2^11) 2048 6 xs scratch

theorem runtime_bounds (xs : List Nat) (scratch : Nat → Buffer)
    (size : xs.length * 8 < 2^63) : SortBounds xs scratch := by
  refine ⟨size, ?_⟩
  split
  · trivial
  split
  · rename_i hd
    apply passes_safe _ _ _ _ _ _ (by decide)
    · unfold dense at hd
      simp only [decide_eq_true_eq] at hd
      unfold denseBins maskValue
      omega
    · intro i hi x
      have cases : i = 0 ∨ i = 1 := by omega
      rcases cases with rfl | rfl
      · simpa only [Nat.pow_zero, Nat.div_one] using (dense_fits xs x).1
      · simpa only [Nat.pow_one] using (dense_fits xs x).2
  · exact passes_safe _ _ _ _ _ _ (by decide) (by decide)
      (fun _ _ _ => Nat.mod_lt _ (by decide))

end Radix
