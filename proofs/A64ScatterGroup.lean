import A64ScatterStep
namespace A64.ISA.Scatter
open Count A64.Data Radix

/-- Track both operands of each output store in program order. The load
    supplying a position can precede a later cursor update or prefetch. -/
def stores (xs : Buffer) (m : Word) : List Ins → Frame → List (Nat × Nat)
  | [], _ => []
  | op::ops, f =>
    let tail := stores xs m ops (stepData xs m f op)
    match op with
    | .out d a => (f.1 a,f.1 d)::tail
    | _ => tail

def expectedStores (d : Nat → Nat) : List Nat → Buffer → List (Nat × Nat)
  | [], _ => []
  | x::xs, h =>
    let pos := h (d x)
    (pos,x) :: expectedStores d xs (put h (d x) ((pos+1)%M))

def StoreCorrect (stage n : Nat) (ops : List Ins) :=
  ∀ (xs : Buffer) (m : Word) (f : Frame), stores xs m ops f =
    expectedStores (digit stage m) ((List.range n).map xs) f.2.1

theorem take_eq (n : Nat) (xs : List Nat) (fits : n ≤ xs.length) :
    (List.range n).map (source xs) = xs.take n := by
  apply List.ext_getElem
  · simp;omega
  intro i hi _
  simp at hi
  simp [source,List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hi fits)]

theorem safe_split (d : Nat → Nat) (len : Nat) (small : len < M) (xs : List Nat)
    (b : Buffers) (safe : WritesInBounds d len xs b.1) (n : Nat) :
    (∀ x ∈ expectedStores d (xs.take n) b.1, x.1 < len) ∧
    WritesInBounds d len (xs.drop n) ((xs.take n).foldl (update true d) b).1 := by
  induction n generalizing xs b with
  | zero => simpa [expectedStores] using safe
  | succ n ih =>
    cases xs with
    | nil => simp [expectedStores,WritesInBounds]
    | cons x xs =>
      obtain ⟨hi,rest⟩ := safe
      have inc := Nat.mod_eq_of_lt (show b.1 (d x)+1 < M by omega)
      have next := ih xs (update true d b x) (by simpa [update,inc] using rest)
      simpa [expectedStores,hi,update,inc] using next

def check (n : Nat) : Bool → List Ins → Bool
  | done, [] => done == decide (n = 1 ∨ n = 3)
  | done, op::ops => allowed n done op && check n (done || moves op) ops

theorem body {l : Count.Layout} {z : Target l} {xs : Buffer} {m : Word} {stage n : Nat}
    {r : Buffer} (c : Config z xs m stage n r) (ops : List Ins) (s : S) (f : Frame)
    (done : Bool) (h : StateAt z xs m n r done s f) (ok : check n done ops = true)
    (safe : ∀ x ∈ accesses xs m ops f, safeAddr l.bins x)
    (lo : ops.any usesLow = true → r 26 = m.toNat % 2^32)
    (writes : ∀ x ∈ stores xs m ops f, x.1 < z.len) :
    StateAt z xs m n r (decide (n = 1 ∨ n = 3))
      ((ops.map (expand stage n)).foldl applyOp s) (ops.foldl (stepData xs m) f) := by
  induction ops generalizing s f done with
  | nil =>
    simp only [check,beq_iff_eq] at ok
    rw [← ok];exact h
  | cons op ops ih =>
    simp only [check,Bool.and_eq_true] at ok
    have rest : validAccess z f op ∧
        (∀ x ∈ accesses xs m ops (stepData xs m f op), safeAddr l.bins x) ∧
        (∀ x ∈ stores xs m ops (stepData xs m f op), x.1 < z.len) := by
      cases op <;> simp [accesses,access,safeAddr,validAccess,stores] at safe writes ⊢
      all_goals first | exact ⟨safe,writes⟩ | exact ⟨safe.1,safe.2,writes⟩ |
        exact ⟨writes.1,safe,writes.2⟩
    exact ih _ _ _ (transfer c h op ok.1 rest.1 (fun e => lo (by simp [e]))) ok.2 rest.2.1
      (fun e => lo (by simp [e])) rest.2.2

theorem independent (op : Ins) (stage n : Nat) (s : S) (a : Nat) :
    applyOp {s with pc := a} (expand stage n op) =
      {applyOp s (expand stage n op) with pc := (a+4)%M} := by
  cases op <;> simp only [expand,lower]
  all_goals repeat' split
  all_goals simp [applyOp,S.base,S.get,S.read,S.write,S.ptr,S.put]
  all_goals repeat' split
  all_goals first | rfl | simp
end A64.ISA.Scatter
