import A64Neon
namespace A64.Data
open Radix

structure Phase where
  code : Blocks
  bulk : Trace
  tail : Trace

def Phase.Valid (p : Phase) (i : Nat) (w : Bool) :=
  decodeBlock p.code.size (20-i%2) p.bulk = some p.code.bulk ∧
  decodeBlock 1 (20-i%2) p.tail = some p.code.tail ∧ Ready p.code i w

structure Stage where
  histogram : Phase
  scatter : Phase
  scan : Trace

def Stage.Valid (p : Stage) (i : Nat) :=
  p.histogram.Valid i false ∧ p.scatter.Valid i true ∧
    decodeLoop p.scan = some (scanBody (decide (6 ≤ i)))

abbrev Table := Nat → Stage

def clip (n : Nat) (b : Buffer) : Buffer := fun i => if i < n then b i else 0

def runPass (p : Stage) (dense : Bool) (bins : Nat) (m : Word)
    (xs : List Nat) (dst : Buffer) :=
  let h := (stream p.histogram.code m xs (fun _ => 0, dst)).1
  let scanned := scanSteps dense ((decodeLoop p.scan).getD []) bins (clip bins h) bins
  let out := (stream p.scatter.code m xs (clip bins (fun j => scanned.ram (j*8)), dst)).2
  List.ofFn (fun i : Fin xs.length => out i.val)

theorem stream_digit (b : Blocks) (m : Word) (xs : List Nat) (s : Buffers)
    (i : Nat) (w : Bool) (ok : Ready b i w) (d : Nat → Nat)
    (eq : ∀ x ∈ xs, digit i m x = d x) (small : xs.length < M) :
    stream b m xs s = xs.foldl (update w d) s := by
  rw [stream_eq _ _ _ _ _ _ ok small]
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, List.foldl_cons, ih _ (fun y hy => eq y (by simp [hy])) (by simp at small; omega)]
    simp only [update, eq x (by simp)]

theorem pass_refine (p : Stage) (i bins : Nat) (m : Word) (xs : List Nat) (dst : Buffer)
    (ok : p.Valid i) (d : Nat → Nat) (eq : ∀ x ∈ xs, digit i m x = d x)
    (size : xs.length < M) (large : bins*8 < M) (mode : i < 6 → bins = 2048)
    (limit : ∀ j, scan (count d xs) j < M) (fits : ∀ x ∈ xs, d x < bins) :
    runPass p (decide (6 ≤ i)) bins m xs dst = countingPass d xs dst := by
  let dense := decide (6 ≤ i)
  have hist : (stream p.histogram.code m xs (fun _ => 0,dst)).1 = count d xs := by
    rw [stream_digit _ _ _ _ _ _ ok.1.2.2 d eq size]
    funext j
    have safe (k : Nat) : 0 + count d xs k < M := by
      have h := limit (k+1)
      rw [scan] at h
      omega
    rw [count_eq _ _ _ safe]
    simp
  have clipped : clip bins (count d xs) = count d xs := by
    funext j
    unfold clip
    split
    · rfl
    · rename_i hj
      rw [Radix.count_eq, group, List.filter_eq_nil_iff.mpr]
      · rfl
      · intro y hy
        simp [show d y ≠ j by have := fits y hy; omega]
  let cur := clip bins (fun j => (scanSteps dense (scanBody dense) bins (count d xs) bins).ram (j*8))
  have mem := (scan_inv dense bins bins _ large (Nat.le_refl _) (by unfold dense; simp; exact mode)
    limit).2.2.2.2.2
  have same (x : Nat) (hx : x ∈ xs) : cur (d x) = scan (count d xs) (d x) := by
    simp [cur, clip, mem, fits x hx]
  have bound : WritesInBounds d xs.length xs cur := by
    suffices aux : ∀ (ys : List Nat) (a b : Buffer),
        (∀ x ∈ ys, a (d x) = b (d x)) → WritesInBounds d xs.length ys b →
        WritesInBounds d xs.length ys a from aux xs cur _ same (scatter_bounds d bins xs fits)
    intro ys
    induction ys with
    | nil => intros; trivial
    | cons x ys ih =>
      intro a b agree h
      have he := agree x (by simp)
      rw [WritesInBounds, he]
      exact ⟨h.1, ih _ _ (by intro y hy; simp [put, agree y (by simp [hy])]) h.2⟩
  unfold runPass countingPass
  dsimp only
  rw [hist, clipped, ok.2.2, stream_digit _ _ _ _ _ _ ok.2.1.2.2 d eq size,
      scatter_eq _ _ _ _ size bound]
  exact congrArg (fun out : Buffer => List.ofFn (fun j : Fin xs.length => out j.val))
    (scatter_congr d xs cur _ dst same)

def runStages (table : Table) (base bins : Nat) (m : Word) (xs : List Nat)
    (scratch : Nat → Buffer) : Nat → List Nat
  | 0 => xs
  | i+1 => runPass (table (base+i)) (decide (6 ≤ base+i)) bins m
      (runStages table base bins m xs scratch i) (scratch i)

theorem stages_eq (table : Table) (base bins : Nat) (m : Word) (xs : List Nat)
    (scratch : Nat → Buffer) (key : Nat → Nat) (r steps : Nat)
    (ok : ∀ i, i < 8 → (table i).Valid i)
    (last : base+steps ≤ 8) (mode : base < 6 → bins = 2048)
    (size : xs.length * 8 < 2^63) (valid : ∀ x ∈ xs, x < M) (hr : 0 < r)
    (bounds : PassBounds key r bins steps xs scratch)
    (digits : ∀ i, i < steps → ∀ x, x < M → digit (base+i) m x = key x / r^i % r) :
    runStages table base bins m xs scratch steps = countingPasses key r xs scratch steps := by
  induction steps with
  | zero => rfl
  | succ i ih =>
    have prev : PassBounds key r bins i xs scratch :=
      ⟨bounds.1, fun j hj => bounds.2 j (by omega)⟩
    rw [runStages, ih (by omega) prev (fun j hj => digits j (by omega)), countingPasses]
    obtain ⟨len, fits, lim, _⟩ := bounds.2 i (by omega)
    have perm := passes_perm key r hr xs i
    rw [← countingPasses_eq key r xs scratch i hr] at perm
    apply pass_refine _ _ _ _ _ _ (ok _ (by omega)) _
      (fun x hx => digits i (by omega) x (valid x (perm.mem_iff.mp hx)))
      (by rw [len]; unfold M; omega) (Nat.lt_trans bounds.1 (by decide))
      (fun h => mode (by omega)) _ fits
    intro j
    exact Nat.lt_of_le_of_lt (lim j) (by unfold M; omega)

def machineSort (bulk tail : Trace) (finish : List Nat) (table : Table) (xs : List Nat) (scratch : Nat → Buffer) :=
  if xs.length < 2 then xs else
    let v := linkedMeasure bulk tail finish xs
    let m := v.1 ^^^ v.2
    let top := peak m.toNat
    if compact top xs.length then runStages table 6 (top+1) m xs scratch 2
    else runStages table 0 2048 m xs scratch 6

theorem machine_eq (bulk tail : Trace) (finish : List Nat) (vec : VectorCode bulk tail finish)
    (table : Table) (ok : ∀ i, i < 8 → (table i).Valid i)
    (xs : List Nat) (scratch : Nat → Buffer) (size : xs.length * 8 < 2^63)
    (valid : ∀ x ∈ xs, x < M) : machineSort bulk tail finish table xs scratch = runtimeSort xs scratch := by
  have bounds := (runtime_bounds xs scratch size).2
  unfold machineSort runtimeSort
  rw [linked_measure_eq bulk tail finish vec]
  split
  · rfl
  rename_i large
  rw [if_neg large] at bounds
  dsimp only
  rw [compact_eq, peak_eq]
  by_cases h : Radix.dense xs = true
  · rw [if_pos h] at bounds
    rw [if_pos h]; unfold Radix.dense at h; rw [if_pos h]
    apply stages_eq _ _ _ _ _ _ _ _ _ ok (by decide) (by omega) size valid (by decide) bounds
    intro i hi x _
    have cases : i = 0 ∨ i = 1 := by omega
    rcases cases with rfl|rfl
    · simp [digit, denseKey]
    · simp only [digit, denseKey]; omega
  · rw [if_neg h] at bounds
    rw [if_neg h]; unfold Radix.dense at h; rw [if_neg h]
    apply stages_eq _ _ _ _ _ _ _ _ _ ok (by decide) (by decide) size valid (by decide) bounds
    intro i hi x hx
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> first | rfl | (simp [digit, M] at *; omega)



def machineMesh (bulk tail : Trace) (finish : List Nat) (table : Table) (code : Code) (pairs : List Op) (scratch : Nat → Buffer)
    (n : Nat) (ts : List Closure.Triangle) : Bool :=
  let keys := machineSort bulk tail finish table (buildEdges code ts) scratch
  (ts.all fun t => decide (t.1.val < n ∧ t.2.1.val < n ∧ t.2.2.val < n)) &&
    (adjacent pairs keys && keys.all fun e =>
      let back := rotateEdge code.flip e
      back != e && lookup code.loop code.last keys back)

theorem machine_mesh (bulk tail : Trace) (finish : List Nat) (vec : VectorCode bulk tail finish)
    (table : Table) (ok : ∀ i, i < 8 → (table i).Valid i)
    (scratch : Nat → Buffer) (n : Nat) (ts : List Closure.Triangle)
    (cap : ts.length ≤ (2^63-1)/24) :
    machineMesh bulk tail finish table expected pairBody scratch n ts = true ↔ Closure.Closed n ts := by
  have eq : buildEdges expected ts = Closure.edges ts := by
    simp only [buildEdges, expected, pack_eq _ 14 13 (by decide), pack_eq _ 13 14 (by decide),
      pack_eq _ 12 13 (by decide), Closure.edges]
  have valid : ∀ e ∈ Closure.edges ts, e < M := by
    intro e he
    obtain ⟨⟨a,b,c⟩, _, h⟩ := List.mem_flatMap.mp he
    simp at h
    unfold M; omega
  have safe := (Closure.checked_closure scratch n ts cap).1
  rw [← mesh_refine scratch n ts cap]
  unfold machineMesh mesh
  rw [eq, machine_eq bulk tail finish vec table ok _ _ safe.1 valid, sort_eq _ _ safe]
end A64.Data
