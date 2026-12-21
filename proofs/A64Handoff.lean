import A64Mask

namespace A64.ISA.Pass
open A64.Data Radix Count

/-- The scan may use x8..x11. Both array pointers, the length, the mask
    and schedule registers survive, as do all cells outside the histogram. -/
def Keep (s t : S) := ∀ i, 12 ≤ i → t.get i = s.get i
def Outside (base bins : Nat) (s t : S) :=
  ∀ a, a < base ∨ base+bins*8 ≤ a → t.ram.get a = s.ram.get a

def reset (dense : Bool) : List Op :=
  if dense then [.literal 8 0,.literal 10 0,.addImm 9 25 8]
  else [.literal 8 0,.literal 9 0]

structure Link where
  start : Piece
  scan : ScanRoute

def Link.Valid (p : Program) (r : Link) :=
  r.start.Valid p (reset r.scan.dense) [] ∧ r.start.endPC = r.scan.pc ∧ r.scan.Valid p

theorem init (p : Program) (r : Link) (valid : r.Valid p) (s : S)
    (base bins : Nat) (h : Buffer) (pc : s.pc = r.start.pc) (live : s.trap = false)
    (len : 0 < bins) (cap : base+bins*8 < M) (ptr : s.get 21 = base)
    (limit : r.scan.dense = true → s.get 25+8 = bins*8)
    (mem : ∀ i, i < bins → s.ram.get (base+i*8) = h i) :
    ∃ t, steps p r.start.body.length s = some t ∧ ScanState r.scan base bins 0 h t ∧
      Keep s t ∧ t.ram = s.ram ∧ t.get 11 = s.get 11 := by
  obtain ⟨v,eq,_⟩ := valid
  refine ⟨_,Piece.exec v pc live,?_⟩
  have cell (i : Nat) (hi : i < bins) : s.read (base+i*8) = h i := by
    rw [S.read,Nat.mod_eq_of_lt (by omega : base+i*8 < M),mem i hi]
  simp [S.get] at ptr limit
  cases d : r.scan.dense <;> simp [d] at limit
  all_goals
    simp [ScanState,reset,d,withPC,eq,len,applyOp,S.put,S.ptr,S.base,S.get,Bank.retrieve,
      live,ptr,limit,Radix.scan,Keep,Nat.mod_eq_of_lt (by omega : bins*8 < M)]
    all_goals first | exact cell | skip
    constructor
    · exact cell
    · intro i hi
      simp [show 8 ≠ i by omega,show 9 ≠ i by omega,show 10 ≠ i by omega]

theorem scan_frame (r : ScanRoute) (base bins j : Nat) (h : Buffer) (s : S)
    (inv : ScanState r base bins j h s) (cap : base+bins*8 < M) (more : j < bins) :
    Keep s (scanPost r s) ∧ Outside base bins s (scanPost r s) := by
  have ptr := inv.2.2.1
  have off := inv.2.2.2.1
  simp [S.get] at ptr off
  cases d : r.dense <;> constructor
  all_goals
    first
    | (intro i hi; change (scanPost r s).get i = _
       simp [scanPost,scanOps,d,withPC,applyOp,S.put,S.ptr,S.get,S.write]
       repeat' split <;> simp [Bank.retrieve,show 8 ≠ i by omega,show 9 ≠ i by omega,
         show 10 ≠ i by omega,show 11 ≠ i by omega])
    | (intro a ha
       simp [scanPost,scanOps,d,withPC,applyOp,S.put,S.ptr,S.base,S.get,S.write]
       split <;> simp [ptr,off,Bank.retrieve,Nat.mod_eq_of_lt (by omega : base+j*8 < M),
         show base+j*8 ≠ a by omega])

theorem scan_small (r : ScanRoute) (s : S) (h : s.get 11 < M) : (scanPost r s).get 11 < M := by
  simp [S.get] at h
  cases d : r.dense <;>
    simp [scanPost,scanOps,d,withPC,applyOp,S.put,S.ptr,S.get,S.write] <;>
    split <;> simp [Bank.retrieve,h] <;> exact Nat.mod_lt _ (by decide)

theorem scan_run (p : Program) (r : ScanRoute) (cert : r.Valid p)
    (base bins : Nat) (h : Buffer) (large : base+bins*8 < M)
    (mode : r.dense = false → bins = 2048) (limit : ∀ i, i ≤ bins → Radix.scan h i < M)
    (s : S) (inv : ScanState r base bins 0 h s) (j : Nat) (fits : j ≤ bins) :
    ∃ t, steps p (j*(r.body.length+1)) s = some t ∧ ScanState r base bins j h t ∧
      Keep s t ∧ Outside base bins s t ∧ (s.get 11 < M → t.get 11 < M) := by
  induction j with
  | zero => exact ⟨s,by simp [steps],inv,fun _ _ => rfl,fun _ _ => rfl,fun h => h⟩
  | succ j ih =>
    obtain ⟨u,path,state,k,f,small⟩ := ih (by omega)
    have start : u.pc = r.pc := state.1.trans (if_pos fits)
    obtain ⟨a,b⟩ := scan_frame r _ _ _ _ u state large fits
    refine ⟨scanPost r u, ?_, scan_progress r base bins j h u state large fits mode
      (limit _ fits),fun i hi => (a i hi).trans (k i hi),fun i hi => (b i hi).trans (f i hi),
      fun e => scan_small r u (small e)⟩
    rw [Nat.succ_mul,steps_add,path,Option.some_bind,scan_block p r cert u start state.2.1]

end A64.ISA.Pass
