import A64Scan

namespace A64

def pairBody : List Op :=
  [.pairPrev 10 11 9, .cmp 10 11, .branchEQ, .addImm 9 9 8, .subsImm 8 8 1, .branchNE]

/-- The taken EQ edge goes to rejection. NE returns to the pair load. -/
def pairLoop (ops : List Op) (mem : Memory) : Nat → State → Bool
  | 0, _ => false
  | fuel+1, s =>
    let head := (ops.take 3).foldl (step mem) s
    if head.back then false else
      let next := (ops.drop 3).foldl (step mem) head
      if next.back then pairLoop ops mem fuel next else true

def adjacent (ops : List Op) (keys : List Nat) : Bool :=
  if keys.length < 2 then true else
    let mem : Memory := fun p => keys[p/8]?.getD 0
    let s : State := {r := fun i => if i = 8 then keys.length-1 else if i = 9 then 8 else 0}
    pairLoop ops mem (keys.length-1) s

theorem pair_loop (mem : Memory) (xs : List Nat) (s : State) (pos : Nat)
    (large : 2 ≤ xs.length) (cap : (pos+xs.length)*8 < M)
    (counter : s.r 8 = xs.length-1) (pointer : s.r 9 = (pos+1)*8)
    (read : ∀ j (h : j < xs.length), mem ((pos+j)*8) % M = xs[j]) :
    pairLoop pairBody mem (xs.length-1) s = Closure.distinct xs := by
  induction xs generalizing pos s with
  | nil => simp at large
  | cons a tail ih =>
    cases tail with
    | nil => simp at large
    | cons b rest =>
      have first := read 0 (by simp)
      have second := read 1 (by simp)
      simp at first second
      simp only [List.length_cons, Nat.add_sub_cancel] at counter cap ⊢
      have next : (pos+1)*8+8 < M := by omega
      have prev : ((pos+1)*8+M-8)%M = pos*8 := by
        rw [show (pos+1)*8+M-8 = pos*8+M by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      let head := (pairBody.take 3).foldl (step mem) s
      let t := (pairBody.drop 3).foldl (step mem) head
      have reject : head.back = decide (a = b) := by
        simp [head, pairBody, step, write, compareU, pointer, prev, first, second]
      have again : t.back = decide (rest.length ≠ 0) := by
        simp [t, head, pairBody, step, write, compareU, counter]
      have ptr : t.r 9 = (pos+1+1)*8 := by
        simp [t, head, pairBody, step, write, compareU, pointer, Nat.mod_eq_of_lt next, Nat.add_mul]
        exact Nat.mod_eq_of_lt (by omega)
      have num : t.r 8 = rest.length := by
        have diff : rest.length+1+M-1 = rest.length+M := by omega
        simp [t, head, pairBody, step, write, compareU, counter, diff, Nat.mod_eq_of_lt (show rest.length < M by omega)]
      rw [pairLoop, Closure.distinct]
      change (if head.back then false else if t.back then pairLoop _ _ _ t else true) = _
      rw [reject, again]
      by_cases eq : a = b
      · simp [eq]
      simp only [eq, decide_false, Bool.false_eq_true, if_false, bne_iff_ne]
      cases rest with
      | nil => simp [Closure.distinct, eq]
      | cons c tail =>
        have recursive := ih t (pos+1) (by simp) (by simp at cap ⊢; omega)
          (by simpa using num) ptr (by
            intro j h
            have hj := read (j+1) (by simp at h ⊢; omega)
            simpa [Nat.add_assoc, Nat.add_comm 1 j] using hj)
        simpa [show (a != b) = true from bne_iff_ne.mpr eq] using recursive


theorem adjacent_eq (xs : List Nat) (cap : xs.length * 8 < M) (valid : ∀ x ∈ xs, x < M) :
    adjacent pairBody xs = Closure.distinct xs := by
  unfold adjacent
  split
  · rename_i small
    match xs with
    | [] | [_] => rfl
    | _::_::_ => simp at small; omega
  · apply pair_loop _ _ _ 0 (by omega) (by simpa using cap) rfl rfl
    intro j h
    simp [List.getElem?_eq_getElem h, Nat.mod_eq_of_lt (valid _ (List.getElem_mem h))]

def mesh (code : Code) (lo hi pairs : List Op) (scratch : Nat → Radix.Buffer)
    (n : Nat) (ts : List Closure.Triangle) : Bool :=
  let keys := sort lo hi (buildEdges code ts) scratch
  (ts.all fun t => decide (t.1.val < n ∧ t.2.1.val < n ∧ t.2.2.val < n)) &&
    (adjacent pairs keys && keys.all fun e =>
      let back := rotateEdge code.flip e
      back != e && lookup code.loop code.last keys back)

theorem mesh_refine (scratch : Nat → Radix.Buffer) (n : Nat) (ts : List Closure.Triangle)
    (cap : ts.length ≤ (2^63-1)/24) :
    mesh expected (scanBody false) (scanBody true) pairBody scratch n ts = true ↔
    Closure.Closed n ts := by
  let xs := buildEdges expected ts
  have eq : xs = Closure.edges ts := by
    simp only [xs, buildEdges, expected, pack_eq _ 14 13 (by decide), pack_eq _ 13 14 (by decide),
      pack_eq _ 12 13 (by decide), Closure.edges]
  have small : ∀ e ∈ xs, e < M := by
    rw [eq]
    intro e he
    obtain ⟨⟨a,b,c⟩, _, h⟩ := List.mem_flatMap.mp he
    simp at h
    unfold M; omega
  have safe := (Closure.checked_closure scratch n ts cap).1
  rw [← eq] at safe
  let keys := sort (scanBody false) (scanBody true) xs scratch
  have perm : keys.Perm xs := by
    unfold keys
    rw [sort_eq _ _ safe]
    exact (Radix.runtime_correct _ _ small).1
  have size : keys.length * 8 < M := by
    rw [perm.length_eq]
    exact Nat.lt_trans safe.1 (by decide)
  have same := adjacent_eq keys size (fun e he => small e (perm.mem_iff.mp he))
  rw [← linked_refine scratch n ts cap]
  unfold mesh
  dsimp only
  rw [same]
  rfl

end A64
