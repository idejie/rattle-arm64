import A64

namespace A64

def scanBody (dense : Bool) : List Op :=
  if dense then
    [.readOffset 11 21 8, .storeOffset 10 21 8, .add 10 11 10, .addImm 8 8 8,
     .cmp 9 8, .branchNE]
  else
    [.readOffset 10 21 8, .storeOffset 9 21 8, .add 9 10 9, .addImm 8 8 8,
     .cmpImm 8 16384, .branchNE]

def scanSteps (dense : Bool) (program : List Op) (bins : Nat) (h : Radix.Buffer) : Nat → State
  | 0 => {r := fun i => if i = 9 ∧ dense then bins*8 else 0,
          ram := fun addr => h (addr/8)}
  | j+1 => program.foldl (step (fun _ => 0)) (scanSteps dense program bins h j)

/-- Both loops use a histogram-relative byte address in x8. -/
def ScanInv (dense : Bool) (bins j : Nat) (h : Radix.Buffer) (s : State) : Prop :=
  s.r 21 = 0 ∧ s.r 8 = j*8 ∧ s.r (if dense then 10 else 9) = Radix.scan h j ∧
  (dense = true → s.r 9 = bins*8) ∧
  (j ≠ 0 → s.back = decide (j ≠ bins)) ∧
  ∀ k, s.ram (k*8) = if k < j then Radix.scan h k else h k

theorem scan_step (dense : Bool) (bins j : Nat) (h : Radix.Buffer) (s : State)
    (inv : ScanInv dense bins j h s) (large : bins*8 < M) (more : j < bins)
    (mode : dense = false → bins = 2048) (limit : Radix.scan h (j+1) < M) :
    ScanInv dense bins (j+1) h ((scanBody dense).foldl (step (fun _ => 0)) s) := by
  obtain ⟨p, offset, total, endReg, _, mem⟩ := inv
  have off : j*8 < M := by omega
  have next : j*8+8 < M := by omega
  have cell : s.ram (j*8) = h j := by simp [mem]
  rw [Radix.scan] at limit
  have small : h j < M := by omega
  have sum : h j + Radix.scan h j < M := by omega
  have written (k : Nat) :
      Radix.put s.ram (j*8) (Radix.scan h j) (k*8) =
        if k < j+1 then Radix.scan h k else h k := by
    by_cases eq : k = j
    · subst k; simp [Radix.put]
    · simp only [Radix.put, if_neg (show k*8 ≠ j*8 by omega), mem]
      split <;> split <;> first | rfl | omega
  cases dense
  · have fixed := mode rfl
    simp only [Bool.false_eq_true, if_false] at total
    simp [ScanInv, scanBody, step, write, compareU, p, offset, total,
      Nat.mod_eq_of_lt off, cell, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt sum,
      Nat.mod_eq_of_lt next, written, Nat.add_mul, Radix.scan]
    all_goals omega
  · have endVal := endReg rfl
    simp only [if_true] at total
    simp [ScanInv, scanBody, step, write, compareU, p, offset, total, endVal,
      Nat.mod_eq_of_lt off, cell, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt sum,
      Nat.mod_eq_of_lt next, written, Nat.add_mul, Radix.scan]
    all_goals omega

theorem scan_inv (dense : Bool) (bins j : Nat) (h : Radix.Buffer)
    (large : bins*8 < M) (upto : j ≤ bins) (mode : dense = false → bins = 2048)
    (limit : ∀ k, Radix.scan h k < M) :
    ScanInv dense bins j h (scanSteps dense (scanBody dense) bins h j) := by
  induction j with
  | zero => cases dense <;> simp [ScanInv, scanSteps, Radix.scan]
  | succ j ih =>
    exact scan_step _ _ _ _ _ (ih (by omega)) large upto mode (limit _)

theorem scatter_congr (d : Nat → Nat) (xs : List Nat) (a b dst : Radix.Buffer)
    (same : ∀ x ∈ xs, a (d x) = b (d x)) :
    Radix.scatter d xs a dst = Radix.scatter d xs b dst := by
  induction xs generalizing a b dst with
  | nil => rfl
  | cons x xs ih =>
    have head := same x (by simp)
    rw [Radix.scatter, Radix.scatter, head]
    apply ih
    intro y mem
    simp [Radix.put, same y (by simp [mem])]

def pass (dense : Bool) (bins : Nat) (ops : List Op) (d : Nat → Nat) (xs : List Nat)
    (dst : Radix.Buffer) :=
  let s := scanSteps dense ops bins (Radix.count d xs) bins
  let out := Radix.scatter d xs (fun j => s.ram (j*8)) dst
  List.ofFn (fun i : Fin xs.length => out i.val)

theorem pass_eq (dense : Bool) (bins : Nat) (d : Nat → Nat) (xs : List Nat)
    (dst : Radix.Buffer) (large : bins*8 < M) (mode : dense = false → bins = 2048)
    (limit : ∀ j, Radix.scan (Radix.count d xs) j < M) (fits : ∀ x ∈ xs, d x < bins) :
    pass dense bins (scanBody dense) d xs dst = Radix.countingPass d xs dst := by
  have inv := scan_inv dense bins bins _ large (Nat.le_refl _) mode limit
  have mem := inv.2.2.2.2.2
  unfold pass Radix.countingPass
  dsimp only
  have eq := scatter_congr d xs (fun j =>
    (scanSteps dense (scanBody dense) bins (Radix.count d xs) bins).ram (j*8))
    (Radix.scan (Radix.count d xs)) dst (fun x hx => by simp [mem, fits x hx])
  rw [eq]

def passes (dense : Bool) (bins : Nat) (ops : List Op) (key : Nat → Nat)
    (r : Nat) (xs : List Nat) (scratch : Nat → Radix.Buffer) : Nat → List Nat
  | 0 => xs
  | i+1 => pass dense bins ops (fun x => key x / r^i % r)
      (passes dense bins ops key r xs scratch i) (scratch i)

theorem passes_eq (dense : Bool) (bins : Nat) (key : Nat → Nat) (r steps : Nat)
    (xs : List Nat) (scratch : Nat → Radix.Buffer)
    (mode : dense = false → bins = 2048) (size : xs.length * 8 < 2^63)
    (bounds : Radix.PassBounds key r bins steps xs scratch) :
    passes dense bins (scanBody dense) key r xs scratch steps =
      Radix.countingPasses key r xs scratch steps := by
  induction steps with
  | zero => rfl
  | succ i ih =>
    have prev : Radix.PassBounds key r bins i xs scratch :=
      ⟨bounds.1, fun j hj => bounds.2 j (by omega)⟩
    obtain ⟨_, fits, lim, _⟩ := bounds.2 i (by omega)
    rw [passes, ih prev, Radix.countingPasses]
    apply pass_eq _ _ _ _ _ (Nat.lt_trans bounds.1 (by decide)) mode _ fits
    intro j
    exact Nat.lt_of_le_of_lt (lim j) (by unfold M; omega)

def sort (lo hi : List Op) (xs : List Nat) (scratch : Nat → Radix.Buffer) :=
  if xs.length < 2 then xs
  else if Radix.dense xs then
    passes true (Radix.denseBins xs) hi (Radix.denseKey xs) (2^32) xs scratch 2
  else passes false 2048 lo id (2^11) xs scratch 6

theorem sort_eq (xs : List Nat) (scratch : Nat → Radix.Buffer) (h : Radix.SortBounds xs scratch) :
    sort (scanBody false) (scanBody true) xs scratch = Radix.runtimeSort xs scratch := by
  obtain ⟨size,bounds⟩ := h
  unfold sort Radix.runtimeSort
  split
  · rfl
  · rename_i large
    rw [if_neg large] at bounds
    split
    · rename_i dense
      rw [if_pos dense] at bounds
      exact passes_eq _ _ _ _ _ _ _ (by simp) size bounds
    · rename_i sparse
      rw [if_neg sparse] at bounds
      exact passes_eq _ _ _ _ _ _ _ (by simp) size bounds

def linkedMesh (code : Code) (lo hi : List Op) (scratch : Nat → Radix.Buffer)
    (n : Nat) (ts : List Closure.Triangle) : Bool :=
  (ts.all fun t => decide (t.1.val < n ∧ t.2.1.val < n ∧ t.2.2.val < n)) &&
    validate code (sort lo hi (buildEdges code ts) scratch)

theorem linked_refine (scratch : Nat → Radix.Buffer) (n : Nat) (ts : List Closure.Triangle)
    (cap : ts.length ≤ (2^63-1)/24) :
    linkedMesh expected (scanBody false) (scanBody true) scratch n ts = true ↔ Closure.Closed n ts := by
  have edges_eq : buildEdges expected ts = Closure.edges ts := by
    simp only [buildEdges, expected, pack_eq _ 14 13 (by decide), pack_eq _ 13 14 (by decide),
      pack_eq _ 12 13 (by decide), Closure.edges]
  have h := (Closure.checked_closure scratch n ts cap).1
  rw [← edges_eq] at h
  rw [linkedMesh, sort_eq _ _ h]
  exact refine _ rfl scratch n ts cap

end A64
