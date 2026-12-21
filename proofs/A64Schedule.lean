import A64Data
namespace A64.Data

/-- MOV and MOVK materialize the reciprocal. UMULH keeps the upper 64 bits. -/
def reciprocal (k : Nat) := if k = 5 then 0xcccccccccccccccd else 0xaaaaaaaaaaaaaaab
def highQuot (k n : Nat) := ((n * reciprocal k) / 2^64) / (if k = 3 then 2 else 4)

abbrev Width (k : Nat) := k = 3 ∨ k = 5 ∨ k = 6

theorem highQuot_eq (k n : Nat) (wk : Width k) (small : n < M) :
    highQuot k n = n / k := by
  unfold M at small
  rcases wk with rfl|rfl|rfl <;> simp [highQuot, reciprocal] <;> omega

/-- MSUB or shifted ADD and SUB compute the residue of n-1.
    CSINC selects zero for an exact group boundary. -/
def residue (k n : Nat) :=
  let q := highQuot k (n-1)
  let product := if k = 6 then q*6 else if k = 3 then q+q*2 else q+q*4
  let r := n-1-product
  if r+1 = k then 0 else r+1

def bulkEnd (k n : Nat) :=
  if n-1 < k-1 then 0 else n - residue k n

theorem dispatch_eq (k n : Nat) (wk : Width k) (small : n < M) :
    bulkEnd k n = k*(n/k) ∧ (n > 0 → residue k n = n%k) := by
  unfold bulkEnd residue
  rw [highQuot_eq k _ wk (by omega)]
  rcases wk with rfl|rfl|rfl <;> simp <;> (repeat' split) <;> omega

/-- The assembly computes max(low32, high32) with CMP/CSEL and then
    executes LSR, CMP, CCMP (fallback C=1) and B.LO. -/
def peak (m : Nat) :=
  let lo := m % 2^32
  let hi := m / 2^32
  if hi < lo then lo else hi

def compact (top len : Nat) : Bool :=
  if top / 2^16 = 0 then decide (top < len) else false

theorem peak_eq (m : Nat) : peak m = max (m % 2^32) (m / 2^32) := by
  simp only [peak]; split <;> omega

theorem compact_eq (top n : Nat) :
    compact top n = decide (top < 65536 ∧ top < n) := by
  unfold compact
  apply Bool.eq_iff_iff.mpr
  split <;> simp <;> omega
end A64.Data
