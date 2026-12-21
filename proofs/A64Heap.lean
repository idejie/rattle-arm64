import A64Sort
namespace A64.Data
open Radix

/-- Word cells indexed by byte addresses. Only aligned 64-bit accesses occur. -/
abbrev Heap := Nat → Nat

def fitsAt (p n : Nat) := p ≠ 0 ∧ p % 8 = 0 ∧ p+n*8 ≤ M
def apart (a n b k : Nat) := a+n*8 ≤ b ∨ b+k*8 ≤ a

def loadRange (h : Heap) (p n : Nat) : Buffer :=
  clip n (fun i => h (p+i*8))

def storeRange (h : Heap) (p n : Nat) (v : Buffer) : Heap :=
  fun a => if p ≤ a ∧ a < p+n*8 ∧ (a-p)%8 = 0 then v ((a-p)/8) else h a

theorem reload (h : Heap) (p n : Nat) (v : Buffer) :
    loadRange (storeRange h p n v) p n = clip n v := by
  funext i
  by_cases hi : i < n
  · simp [loadRange, clip, storeRange, Nat.add_sub_cancel_left, hi]
  · simp [loadRange, clip, hi]

theorem other (h : Heap) (p n q k : Nat) (v : Buffer) (sep : apart p n q k) :
    loadRange (storeRange h p n v) q k = loadRange h q k := by
  funext i
  unfold loadRange clip storeRange apart at *
  split
  · dsimp only; rw [if_neg (by omega)]
  · rfl

def array (h : Heap) (p n : Nat) := List.ofFn (fun i : Fin n => h (p+i.val*8))

theorem array_eq (h : Heap) (p n : Nat) (v : Buffer) :
    array (storeRange h p n v) p n = List.ofFn (fun i : Fin n => v i.val) := by
  apply List.ext_getElem (by simp [array])
  intro i hi _
  simp [array] at hi
  simp [array, storeRange, Nat.add_sub_cancel_left, hi]

structure Layout where
  src : Nat
  tmp : Nat
  hist : Nat
  len : Nat
  bins : Nat

def Layout.Valid (l : Layout) :=
  fitsAt l.src l.len ∧ fitsAt l.tmp l.len ∧ fitsAt l.hist l.bins ∧
  apart l.src l.len l.tmp l.len ∧ apart l.hist l.bins l.src l.len ∧
  apart l.hist l.bins l.tmp l.len

def buf (l : Layout) (i : Nat) := if i%2 = 0 then l.src else l.tmp

/-- Pass zero receives calloc storage. Later passes clear the same region
    with bzero. Materialize each phase before reading its successor. -/
def heapPass (l : Layout) (stage : Stage) (dense : Bool) (m : Word)
    (i : Nat) (h : Heap) : Heap :=
  let xs := array h (buf l i) l.len
  let dest := buf l (i+1)
  let cleared := storeRange h l.hist l.bins (fun _ => 0)
  let dst := loadRange cleared dest l.len
  let counts := stream stage.histogram.code m xs (loadRange cleared l.hist l.bins, dst)
  let counted := storeRange cleared l.hist l.bins counts.1
  let scan := scanSteps dense ((decodeLoop stage.scan).getD []) l.bins
    (loadRange counted l.hist l.bins) l.bins
  let scanned := storeRange counted l.hist l.bins (fun j => scan.ram (j*8))
  let result := stream stage.scatter.code m xs
    (loadRange scanned l.hist l.bins, loadRange scanned dest l.len)
  let done := storeRange scanned l.hist l.bins result.1
  storeRange done dest l.len result.2

theorem heapPass_eq (l : Layout) (stage : Stage) (dense : Bool) (m : Word)
    (i : Nat) (h : Heap) (ok : l.Valid) :
    array (heapPass l stage dense m i h) (buf l (i+1)) l.len =
      runPass stage dense l.bins m (array h (buf l i) l.len)
        (loadRange h (buf l (i+1)) l.len) := by
  have sep : apart l.hist l.bins (buf l (i+1)) l.len := by
    unfold buf
    split
    · exact ok.2.2.2.2.1
    · exact ok.2.2.2.2.2
  have clear : clip l.bins (fun _ => 0) = fun _ => 0 := by funext; simp [clip]
  simp only [heapPass, array_eq, reload, other _ _ _ _ _ _ sep, clear, runPass]
  apply List.ext_getElem (by simp [array])
  intro j _ _
  rw [List.getElem_ofFn, List.getElem_ofFn]

def heapRun (l : Layout) (table : Table) (base : Nat) (m : Word) (h : Heap) : Nat → Heap
  | 0 => h
  | i+1 => heapPass l (table (base+i)) (decide (6 ≤ base+i)) m i (heapRun l table base m h i)

def scratchAt (l : Layout) (table : Table) (base : Nat) (m : Word) (h : Heap) (i : Nat) :=
  loadRange (heapRun l table base m h i) (buf l (i+1)) l.len

theorem heapRun_eq (l : Layout) (table : Table) (base : Nat) (m : Word)
    (h : Heap) (steps : Nat) (ok : l.Valid) :
    array (heapRun l table base m h steps) (buf l steps) l.len =
      runStages table base l.bins m (array h l.src l.len) (scratchAt l table base m h) steps := by
  induction steps with
  | zero => rfl
  | succ i ih =>
    rw [heapRun, heapPass_eq _ _ _ _ _ _ ok, ih, runStages]
    rfl

def Outside (l : Layout) (a : Nat) :=
  (a < l.src ∨ l.src+l.len*8 ≤ a) ∧ (a < l.tmp ∨ l.tmp+l.len*8 ≤ a) ∧
  (a < l.hist ∨ l.hist+l.bins*8 ≤ a)

theorem untouched (l : Layout) (table : Table) (base : Nat) (m : Word) (h : Heap)
    (steps a : Nat) (out : Outside l a) : heapRun l table base m h steps a = h a := by
  have keep (p n : Nat) (ext : a < p ∨ p+n*8 ≤ a) (ram : Heap) (v : Buffer) :
      storeRange ram p n v a = ram a := if_neg (by omega)
  induction steps with
  | zero => rfl
  | succ i ih =>
    have dst : a < buf l (i+1) ∨ buf l (i+1)+l.len*8 ≤ a := by
      unfold buf; split
      · exact out.1
      · exact out.2.1
    simp only [heapRun, heapPass, keep _ _ dst, keep _ _ out.2.2, ih]

end A64.Data
