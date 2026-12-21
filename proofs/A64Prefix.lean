import A64Tail
namespace A64.ISA

structure ScanRoute where
  pc : Nat
  dense : Bool
  body : List Op

def ScanRoute.exitPC (r : ScanRoute) := (bump r.pc r.body.length + 4)%M

def scanOps (dense : Bool) : List Op :=
  let a := if dense then 10 else 9
  [.mem (a+1) 21 8 1 true false true, .mem a 21 8 1 true false false,
   .plus a (a+1) a 0, .addImm 8 8 8,
   if dense then .sub 31 9 8 false true else .sub 31 8 16384 true true]

def ScanRoute.Valid (p : Program) (r : ScanRoute) :=
  r.pc < M ∧ block p (r.body.length+1) r.pc = some (r.body ++ [.test r.pc 1]) ∧
  padded r.body = scanOps r.dense

def ScanState (r : ScanRoute) (base bins j : Nat) (h : Radix.Buffer) (s : S) :=
  s.pc = (if j < bins then r.pc else r.exitPC) ∧ s.trap = false ∧
  s.get 21 = base ∧ s.get 8 = j*8 ∧ s.get (if r.dense then 10 else 9) = Radix.scan h j ∧
  (r.dense = true → s.get 9 = bins*8) ∧
  ∀ k, k < bins → s.read (base+k*8) = if k < j then Radix.scan h k else h k

def scanPost (r : ScanRoute) (s : S) : S :=
  applyOp (withPC ((scanOps r.dense).foldl applyOp s) (bump r.pc r.body.length)) (.test r.pc 1)

set_option maxHeartbeats 800000 in
theorem scan_progress (r : ScanRoute) (base bins j : Nat) (h : Radix.Buffer) (s : S)
    (inv : ScanState r base bins j h s) (large : base+bins*8 < M) (more : j < bins)
    (mode : r.dense = false → bins = 2048) (limit : Radix.scan h (j+1) < M) :
    ScanState r base bins (j+1) h (scanPost r s) := by
  obtain ⟨_,live,p,off,total,bound,mem⟩ := inv
  have cell : s.read (base+j*8) = h j := by simp [mem j more]
  have next : j*8+8 < M := by omega
  rw [Radix.scan] at limit
  have small : h j < M := by omega
  have sum : h j + Radix.scan h j < M := by omega
  have written (k : Nat) (hk : k < bins) :
      (s.write (base+j*8) (Radix.scan h j)).read (base+k*8) =
        if k < j+1 then Radix.scan h k else h k := by
    simp only [S.read,S.write,Bank.retrieve,Nat.mod_eq_of_lt (show base+j*8 < M by omega),
      Nat.mod_eq_of_lt (show base+k*8 < M by omega)]
    by_cases eq : k = j
    · subst k; simp
    · rw [if_neg (by omega : base+j*8 ≠ base+k*8)]
      have old := mem k hk
      simp only [S.read,Nat.mod_eq_of_lt (show base+k*8 < M by omega)] at old
      rw [old]; split <;> split <;> first | rfl | omega
  have endVal := bound
  cases d : r.dense <;> simp [d] at total endVal mode
  all_goals
    simp [S.get] at p off total; try simp [S.get] at endVal
    simp [ScanState,scanPost,scanOps,withPC,applyOp,S.ptr,S.put,S.get,S.base,
      Bank.retrieve,S.write,d,live,p,off,total,endVal,cell,Nat.mod_eq_of_lt small,
      Nat.mod_eq_of_lt sum,Nat.mod_eq_of_lt next,cond,cmp,ScanRoute.exitPC,
      Radix.scan,Nat.add_mul]
    split <;> simp [Bank.retrieve,p,endVal,Nat.add_comm (h j) (Radix.scan h j)] <;> constructor
    all_goals first | exact written | (split <;> first | rfl | omega)

theorem scan_block (p : Program) (r : ScanRoute) (cert : r.Valid p)
    (s : S) (start : s.pc = r.pc) (live : s.trap = false) :
    steps p (r.body.length+1) s = some (scanPost r s) := by
  have raw := cert.2.1
  rw [← start] at raw
  have sim := simulate p _ s _ live raw
  have pad := pad_general r.body s s.pc (start.symm ▸ cert.1 : s.pc < M) (by
    intro op mem u a
    by_cases hn : op = .nop
    · subst op; rfl
    have hh : op ∈ padded r.body := List.mem_filter.mpr ⟨mem,by simp [hn]⟩
    rw [cert.2.2] at hh
    cases d : r.dense <;> rw [d] at hh <;> simp [scanOps] at hh <;>
      rcases hh with h|h|h|h|h <;> subst op <;> rfl)
  rw [cert.2.2] at pad
  change r.body.foldl applyOp s = _ at pad
  rw [List.length_append,List.foldl_append,pad,start] at sim
  exact sim

/-- Each iteration consumes exactly the physical block length including padding. -/
theorem scan_steps (p : Program) (r : ScanRoute) (cert : r.Valid p)
    (base bins : Nat) (h : Radix.Buffer) (large : base+bins*8 < M)
    (mode : r.dense = false → bins = 2048) (limit : ∀ i, i ≤ bins → Radix.scan h i < M)
    (s : S) (inv : ScanState r base bins 0 h s) (j : Nat) (fits : j ≤ bins) :
    ∃ t, steps p (j*(r.body.length+1)) s = some t ∧ ScanState r base bins j h t := by
  induction j with
  | zero => exact ⟨s,by simp [steps],inv⟩
  | succ j ih =>
    obtain ⟨u,path,state⟩ := ih (by omega)
    have start : u.pc = r.pc := state.1.trans (if_pos fits)
    refine ⟨scanPost r u, ?_, scan_progress r base bins j h u state large fits mode
      (limit _ fits)⟩
    rw [Nat.succ_mul,steps_add,path,Option.some_bind,scan_block p r cert u start state.2.1]

theorem scan_refines (p : Program) (r : ScanRoute) (cert : r.Valid p)
    (base bins : Nat) (h : Radix.Buffer) (large : base+bins*8 < M)
    (mode : r.dense = false → bins = 2048) (limit : ∀ i, i ≤ bins → Radix.scan h i < M)
    (s : S) (inv : ScanState r base bins 0 h s) :
    ∃ t, steps p (bins*(r.body.length+1)) s = some t ∧ t.pc = r.exitPC ∧
      t.trap = false ∧ ∀ i, i < bins → t.read (base+i*8) = Radix.scan h i := by
  obtain ⟨t,path,pc,live,_,_,_,_,ram⟩ :=
    scan_steps p r cert base bins h large mode limit s inv bins (Nat.le_refl _)
  exact ⟨t,path,by simpa using pc,live,fun i hi => (ram i hi).trans (if_pos hi)⟩
end A64.ISA
