import A64Schedule
namespace A64.Data
open Radix

def source (xs : List Nat) : Buffer := fun i => xs[i]?.getD 0

theorem group_eq (w : Bool) (d : Nat → Nat) (xs : List Nat) (s : Buffers) (n : Nat)
    (fits : n ≤ xs.length) :
    groupStep w d (source xs) s n = (xs.take n).foldl (update w d) s := by
  induction n with
  | zero => simp [groupStep]
  | succ n ih =>
    have h : n < xs.length := fits
    rw [groupStep, ih (by omega), List.take_succ_eq_append_getElem h, List.foldl_append]
    simp [source, List.getElem?_eq_getElem h]

/-- The scalar tail uses SUBS. Three-key groups compare a forward counter,
    while five- and six-key groups subtract from a negated counter. -/
def back (n pos stop : Nat) : Bool :=
  let w := BitVec.ofNat 64
  if n = 1 then w (stop-pos) - 1 != 0
  else if n = 3 then w pos + w n != w stop
  else -w pos - w n != -w stop

theorem back_eq (n pos stop : Nat) (more : pos+n ≤ stop) (small : stop < M) :
    back n pos stop = decide (pos+n ≠ stop) := by
  have inj (a b : Nat) (ha : a < M) (hb : b < M) :
      BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
    refine ⟨fun h => ?_, congrArg _⟩
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using
      congrArg BitVec.toNat h
  unfold back
  dsimp only
  split
  · have sub (x : Word) : x - 1 = 0 ↔ x = 1 := by bv_decide
    apply Bool.eq_iff_iff.mpr
    simp only [bne_iff_ne, ne_eq, sub, decide_eq_true_eq]
    have eq := inj (stop-pos) 1 (by omega) (by decide)
    change (BitVec.ofNat 64 (stop-pos) = 1 ↔ _) at eq
    rw [eq]; omega
  · have eq := inj (pos+n) stop (by omega) small
    rw [BitVec.ofNat_add] at eq
    split <;> apply Bool.eq_iff_iff.mpr <;>
      simp only [bne_iff_ne, ne_eq, ← BitVec.neg_add, BitVec.neg_inj, eq, decide_eq_true_eq]

def batches (ops : List Ins) (m : Word) (n stop : Nat) : Nat → Nat → List Nat → Buffers → Buffers
  | 0, _, _, s => s
  | k+1, pos, xs, s =>
    let next := execute ops (source xs) m s
    if back n pos stop then batches ops m n stop k (pos+n) (xs.drop n) next else next

theorem batches_eq (ops : List Ins) (m : Word) (stage n k : Nat) (w : Bool)
    (ok : Correct stage n w ops) (xs : List Nat) (s : Buffers) (fits : n*k ≤ xs.length)
    (pos stop : Nat) (limit : stop = pos + n*k) (small : stop < M) :
    batches ops m n stop k pos xs s = (xs.take (n*k)).foldl (update w (digit stage m)) s := by
  induction k generalizing pos xs s with
  | zero => simp [batches]
  | succ k ih =>
    rw [Nat.mul_succ] at fits limit ⊢
    rw [batches, back_eq n pos stop (by omega) small]
    have recEq := ih (xs.drop n) (execute ops (source xs) m s) (by simp; omega) (pos+n) (by omega)
    have eq := List.take_append_drop n (xs.take (n+n*k))
    rw [List.take_take, Nat.min_eq_left (by omega), ← List.take_drop] at eq
    rw [Nat.add_comm (n*k), ← eq, List.foldl_append]
    split
    · rw [recEq, execute, ok, group_eq _ _ _ _ _ (by omega)]
    · rename_i h
      simp at h
      rw [show n*k = 0 by omega, execute, ok, group_eq _ _ _ _ _ (by omega)]
      simp

structure Blocks where
  bulk : List Ins
  tail : List Ins
  size : Nat

def Ready (b : Blocks) (stage : Nat) (w : Bool) :=
  Width b.size ∧ Correct stage b.size w b.bulk ∧ Correct stage 1 w b.tail

def stream (b : Blocks) (m : Word) (xs : List Nat) (s : Buffers) :=
  let stop := bulkEnd b.size xs.length
  let t := xs.drop stop
  batches b.tail m 1 t.length t.length 0 t (batches b.bulk m b.size stop (stop / b.size) 0 xs s)

theorem stream_eq (b : Blocks) (m : Word) (xs : List Nat) (s : Buffers)
    (stage : Nat) (w : Bool) (ok : Ready b stage w) (small : xs.length < M) :
    stream b m xs s = xs.foldl (update w (digit stage m)) s := by
  unfold stream
  dsimp only
  have pos : 0 < b.size := by have := ok.1; unfold Width at this; omega
  rw [(dispatch_eq b.size xs.length ok.1 small).1, Nat.mul_div_cancel_left _ pos]
  have lim : b.size * (xs.length / b.size) ≤ xs.length := by
    rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  rw [batches_eq _ _ _ _ _ _ ok.2.2 _ _ (by simp) _ _ (by simp) (by simp; omega),
      batches_eq _ _ _ _ _ _ ok.2.1 _ _ lim _ _ (by simp) (by omega),
      Nat.one_mul, List.take_length, ← List.foldl_append, List.take_append_drop]

theorem count_eq (d : Nat → Nat) (xs : List Nat) (s : Buffers)
    (safe : ∀ j, s.1 j + count d xs j < M) :
    ∀ j, (xs.foldl (update false d) s).1 j = s.1 j + count d xs j := by
  induction xs generalizing s with
  | nil => intro j; rfl
  | cons x xs ih =>
    have fits := safe (d x)
    simp [count, put] at fits
    have inc : s.1 (d x) + 1 < M := by omega
    have eq : ∀ j, (update false d s x).1 j + count d xs j = s.1 j + count d (x::xs) j := by
      intro j
      simp [update, count, put, Nat.mod_eq_of_lt inc]
      split <;> simp_all <;> omega
    intro j
    rw [List.foldl_cons, ih _ (fun k => by rw [eq]; exact safe k), eq]

theorem scatter_eq (d : Nat → Nat) (xs : List Nat) (s : Buffers) (len : Nat)
    (small : len < M) (safe : WritesInBounds d len xs s.1) :
    (xs.foldl (update true d) s).2 = scatter d xs s.1 s.2 := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    have inc := Nat.mod_eq_of_lt (show s.1 (d x)+1 < M by have := safe.1; omega)
    rw [List.foldl_cons, ih _ (by simpa [update, inc] using safe.2)]
    simp [update, scatter, inc]
end A64.Data
