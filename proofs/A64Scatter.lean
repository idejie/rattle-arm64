import A64ScatterPass
namespace A64.ISA.Scatter
open Count A64.Data Radix

/-- A slice of a stable pass. The bulk loop can leave a remainder and
    the tail loop can start with a nonempty, already scattered prefix. -/
structure Prefix (d : Nat → Nat) (all seen xs later : List Nat) (b : Buffers) : Prop where
  split : all = seen ++ (xs ++ later)
  cur : ∀ j, b.1 j = scan (count d all) j + count d seen j
  stable : Matches d (scan (count d all)) b.2 seen

theorem initial (d : Nat → Nat) (xs later : List Nat) (dst : Buffer) :
    Prefix d (xs++later) [] xs later (scan (count d (xs++later)),dst) := by
  refine ⟨rfl,fun j => by simp [count],?_⟩
  simp [Matches,Radix.group]

theorem room (d : Nat → Nat) (all : List Nat) (j : Nat) :
    scan (count d all) j + count d all j ≤ all.length := by
  rw [← scan,scan_eq,(bucket_perm d all (j+1)).length_eq]
  exact List.length_filter_le _ _

theorem next_cursor (d : Nat → Nat) (all seen : List Nat) (h : Buffer) (x : Nat)
    (cur : ∀ j, h j = scan (count d all) j + count d seen j) :
    ∀ j, put h (d x) (h (d x)+1) j = scan (count d all) j + count d (seen++[x]) j := by
  intro j
  by_cases eq : j = d x
  · subst j; simp [put,cur,Radix.count_eq,Radix.group,List.filter_append,Nat.add_assoc]
  · simp [put,cur,Radix.count_eq,Radix.group,List.filter_append,eq,Ne.symm eq]

theorem positions (d : Nat → Nat) (all seen xs later : List Nat) (b : Buffers)
    (split : all = seen ++ (xs ++ later)) (small : all.length < M)
    (cur : ∀ j, b.1 j = scan (count d all) j + count d seen j) :
    WritesInBounds d all.length xs b.1 ∧
    ∀ j, (xs.foldl (update true d) b).1 j = scan (count d all) j + count d (seen++xs) j := by
  induction xs generalizing b seen with
  | nil => simpa [WritesInBounds] using cur
  | cons x xs ih =>
    have less : count d seen (d x) < count d all (d x) := by
      rw [split,Radix.count_eq,Radix.count_eq]
      simp [Radix.group,List.filter_append,List.filter_cons]
    have ok : b.1 (d x) < all.length := by
      rw [cur];have := room d all (d x);omega
    have inc := Nat.mod_eq_of_lt (show b.1 (d x)+1 < M by omega)
    have rec := ih (seen++[x]) (update true d b x) (by simpa using split)
      (by simpa [update,inc] using next_cursor d all seen b.1 x cur)
    simpa [WritesInBounds,update,inc,ok] using rec

variable {l : Count.Layout}

/-- Every processed occurrence has the physical slot of its rank among
    equal digits. The index refers to the original order, including ties. -/
def Stable (z : Target l) (d : Nat → Nat) (all processed : List Nat) (t : S) :=
  ∀ j i x, (Radix.group d processed j)[i]? = some x →
    let pos := scan (count d all) j + i
    pos < z.len ∧ (z.dst+pos*8)%8 = 0 ∧ z.dst+pos*8+8 ≤ z.dst+z.len*8 ∧
    t.read (z.dst+pos*8) = x

theorem stable_slots (z : Target l) (d : Nat → Nat) (all seen xs later : List Nat)
    (b : Buffers) (t : S) (len : all.length = z.len) (pre : Prefix d all seen xs later b)
    (out : Output z (scatter d xs b.1 b.2) t.ram) : Stable z d all (seen++xs) t := by
  intro j i x hx
  have less := (List.getElem?_eq_some_iff.mp hx).choose
  rw [← Radix.count_eq] at less
  have more : count d (seen++xs) j ≤ count d all j := by
    rw [pre.split,Radix.count_eq,Radix.count_eq]
    simp [Radix.group,List.filter_append]
  have bound : scan (count d all) j+i < z.len := by have := room d all j;omega
  have ok := scatter_prefix d all xs seen later b.1 b.2 pre.split pre.cur pre.stable j i x hx
  have cap := z.bound
  refine ⟨bound,by simp [Nat.add_mod,z.aligned.1],by omega,?_⟩
  rw [S.read,Nat.mod_eq_of_lt (by omega : z.dst+(scan (count d all) j+i)*8 < M)]
  exact (out.cells _ bound).trans ok

def Final (z : Target l) (d : Nat → Nat) (all seen xs : List Nat) (b : Buffers) (t : S) :=
  Stable z d all (seen++xs) t ∧ Output z (scatter d xs b.1 b.2) t.ram ∧
  ∀ j, j < l.bins → t.ram.get (l.hist+j*8) =
    scan (count d all) j + count d (seen++xs) j

theorem result (img : Image) (e : Env) (r : Count.Route)
    (cert : Valid (program img e) r) (fit : r.Fits img) (z : Target l) (m : Word)
    (all seen xs later : List Nat) (b : Buffers) (s : S) (input : Input r l m xs)
    (cursor : Cursor r z m s) (view : Memory z xs b s)
    (bounded : Bounded r s) (k : Nat) (size : l.len = r.n*k)
    (len : all.length = z.len) (pre : Prefix (digit r.stage m) all seen xs later b) :
    WritesInBounds (digit r.stage m) z.len xs b.1 ∧
    k*(r.ops.length+1) < sortBudget img l.len ∧
    ∃ t, run (program img e) r.exitPC (sortBudget img l.len) s = some t ∧
      steps (program img e) (k*(r.ops.length+1)) s = some t ∧ t.pc = r.exitPC ∧
      t.trap = false ∧ Final z (digit r.stage m) all seen xs b t := by
  have cap := z.bound
  obtain ⟨safe,cur⟩ := positions _ _ _ _ _ _ pre.split (by omega) pre.cur
  rw [len] at safe
  have limit : k*(r.ops.length+1) < sortBudget img l.len := by
    have width := cert.2.1
    have le : k ≤ l.len := by rcases width with a|a|a <;> rw [a] at size <;> omega
    rw [Nat.mul_comm]
    dsimp only [sortBudget]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul fit.2
      (show k ≤ 1+l.len+max 2048 (min l.len 65536) by omega)) (by omega)
  obtain ⟨t,trace,pc,live,bins,out,_,_,_,_⟩ :=
    loop _ _ cert fit.1 z _ _ _ _ input cursor view safe bounded k size
  obtain ⟨hs,hr⟩ := trace.enough _ limit
  rw [scatter_eq _ _ _ _ (by omega) safe] at out
  exact ⟨safe,limit,t,hr,hs,pc,live,stable_slots _ _ _ _ _ _ _ _ len pre out,out,
    fun j hj => (bins j hj).trans (cur j)⟩
end A64.ISA.Scatter
