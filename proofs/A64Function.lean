import A64Heap
namespace A64.Data
open Radix

structure Kernel where
  vector : Trace
  tail : Trace
  horizontal : List Nat
  table : Table

def Kernel.Valid (k : Kernel) :=
  VectorCode k.vector k.tail k.horizontal ∧ ∀ i, i < 8 → (k.table i).Valid i

structure CPU where
  reg : Nat → Nat
  sp : Nat
  mem : Heap

/-- Slot order follows the five STP pairs. x27 and x28 stay live. -/
def saved (r : Buffer) (i : Nat) := if i < 8 then r (26-i) else r (21+i)
def slot (j : Nat) := if j ≤ 26 then 26-j else j-21

def enter (c : CPU) := storeRange c.mem (c.sp-80) 10 (saved c.reg)

def restore (c : CPU) (ram : Heap) (volatile : Buffer) : CPU :=
  let frame := loadRange ram (c.sp-80) 10
  let regs := fun j => if j < 19 then volatile j else
    if j = 27 ∨ j = 28 then c.reg j else frame (slot j)
  ⟨regs,c.sp-80+80,ram⟩

def preserved (c r : CPU) := r.sp = c.sp ∧ ∀ j, 19 ≤ j → j ≤ 30 → r.reg j = c.reg j

theorem restore_ok (c : CPU) (ram : Heap) (volatile : Buffer) (stack : 80 ≤ c.sp)
    (frame : loadRange ram (c.sp-80) 10 = loadRange (enter c) (c.sp-80) 10) :
    preserved c (restore c ram volatile) := by
  unfold preserved restore
  dsimp only
  rw [frame, enter, reload]
  refine ⟨by omega, ?_⟩
  intro j lo hi
  simp only [slot, clip, saved]
  repeat' split
  all_goals first | rfl | omega | (congr 1; omega)

structure Plan where
  mask : Word
  dense : Bool
  bins : Nat

def plan (k : Kernel) (xs : List Nat) : Plan :=
  let v := linkedMeasure k.vector k.tail k.horizontal xs
  let m := v.1 ^^^ v.2
  let top := peak m.toNat
  let d := compact top xs.length
  ⟨m, d, if d then top+1 else 2048⟩

def Plan.base (p : Plan) := if p.dense then 6 else 0
def Plan.steps (p : Plan) := if p.dense then 2 else 6

def layout (c : CPU) (tmp hist : Nat) (p : Plan) : Layout :=
  ⟨c.reg 0, tmp, hist, c.reg 1, p.bins⟩

def input (c : CPU) := array c.mem (c.reg 0) (c.reg 1)

/-- Preserve the incoming slice across calls. The allocator's volatile
    registers are arbitrary. Only x0 returns the fresh pointer. -/
def external (r clobber : Buffer) (result : Nat) : Buffer :=
  fun j => if j = 0 then result else if j < 19 then clobber j else r j

def install (c : CPU) (p : Plan) (tmp hist : Nat) (v w : Buffer) : Buffer :=
  let r := put (put c.reg 22 (c.reg 1)) 19 (c.reg 0)
  let a := external r v tmp
  let b := put (put (put a 20 (a 0)) 23 p.mask.toNat) 26 (p.mask.toNat % 2^32)
  let d := if p.dense then put b 25 ((p.bins-1)*8) else b
  let z := external d w hist
  let t := put z 21 (z 0)
  put t (if p.dense then 24 else 23) (t 22 - 1)

def liveLayout (c : CPU) (p : Plan) (tmp hist : Nat) (v w : Buffer) : Layout :=
  let r := install c p tmp hist v w
  ⟨r 19, r 20, r 21, r 22, if p.dense then (r 25 + 8)/8 else 2048⟩

theorem installed (k : Kernel) (c : CPU) (tmp hist : Nat) (v w : Buffer) :
    let p := plan k (input c)
    let r := install c p tmp hist v w
    liveLayout c p tmp hist v w = layout c tmp hist p ∧
    r (if p.dense then 24 else 23) = c.reg 1 - 1 ∧
    (p.dense → r 23 = p.mask.toNat ∧ r 26 = p.mask.toNat % 2^32 ∧ r 25 + 8 = p.bins*8) := by
  simp only [liveLayout, layout, install, plan, external, put]
  unfold plan; dsimp only
  generalize compact _ _ = d
  cases d <;> simp [liveLayout, layout, install, external, put] <;> omega
def runHeap (k : Kernel) (c : CPU) (tmp hist : Nat) :=
  let p := plan k (input c)
  heapRun (liveLayout c p tmp hist c.reg c.reg) k.table p.base p.mask (enter c) p.steps

theorem scratch_irrel (xs : List Nat) (a b : Nat → Buffer) :
    runtimeSort xs a = runtimeSort xs b := by
  unfold runtimeSort
  split
  · rfl
  split
  · rw [countingPasses_eq _ _ _ a _ (by decide), countingPasses_eq _ _ _ b _ (by decide)]
  · rw [countingPasses_eq _ _ _ a _ (by decide), countingPasses_eq _ _ _ b _ (by decide)]

theorem heap_result (k : Kernel) (c : CPU) (tmp hist : Nat) (scratch : Nat → Buffer)
    (valid : k.Valid) (big : 2 ≤ c.reg 1) (size : c.reg 1 * 8 < 2^63)
    (keys : ∀ x ∈ input c, x < M) (stack : apart (c.sp-80) 10 (c.reg 0) (c.reg 1))
    (ok : (layout c tmp hist (plan k (input c))).Valid) :
    array (runHeap k c tmp hist) (c.reg 0) (c.reg 1) = runtimeSort (input c) scratch := by
  let xs := input c
  let p := plan k xs
  let l := layout c tmp hist p
  have len : xs.length = c.reg 1 := by simp [xs, input, array]
  have src : array (enter c) l.src l.len = xs := by
    apply List.ext_getElem (by simp [xs, input, array, l, layout])
    intro i hi _
    simp [array, l, layout] at hi
    simp only [xs, input, array, enter, List.getElem_ofFn, l, layout, storeRange]
    unfold apart at stack
    rw [if_neg (by omega)]
  have last : buf l p.steps = l.src := by unfold buf Plan.steps; split <;> rfl
  have exec := heapRun_eq l k.table p.base p.mask (enter c) p.steps ok
  rw [last, src] at exec
  let prior := scratchAt l k.table p.base p.mask (enter c)
  have eq := machine_eq _ _ _ valid.1 _ valid.2 xs prior (by rwa [len]) keys
  unfold runHeap
  dsimp only
  rw [(installed k c tmp hist c.reg c.reg).1]
  change array (heapRun l k.table p.base p.mask (enter c) p.steps) l.src l.len = runtimeSort xs scratch
  rw [exec, scratch_irrel _ scratch prior, ← eq]
  unfold machineSort
  rw [if_neg (show ¬xs.length < 2 by omega)]
  simp only [prior, l, layout, p, Plan.base, Plan.steps, plan]
  split <;> rfl

inductive Call where
  | malloc (bytes : Nat)
  | calloc (count bytes : Nat)
  | bzero (ptr bytes : Nat)
  | free (ptr : Nat)
  deriving DecidableEq, Repr

structure Exit where
  cpu : CPU
  pc : Nat
  calls : List Call

inductive Outcome where
  | trap (calls : List Call)
  | returned (out : Exit)

def cleanup (p : Plan) (tmp hist : Nat) :=
  List.replicate (p.steps-1) (Call.bzero hist (p.bins*8)) ++ [.free hist,.free tmp]

/-- Successful external calls respect the Darwin preserved registers.
    The nonempty path restores LR before the tail branch to free. -/
def executeSort (k : Kernel) (c : CPU) (tmp hist : Nat) (volatile : Buffer) : Outcome :=
  if c.reg 1 < 2 then
    let r := restore c (enter c) c.reg
    .returned ⟨r, r.reg 30, []⟩
  else
    let p := plan k (input c)
    let alloc := Call.malloc (c.reg 1 * 8)
    if tmp = 0 then .trap [alloc] else
      let zero := Call.calloc 1 (p.bins*8)
      if hist = 0 then .trap [alloc,zero] else
        let r := restore c (runHeap k c tmp hist) volatile
        .returned ⟨r, r.reg 30, alloc :: zero :: cleanup p tmp hist⟩

def separation (l : Layout) (sp : Nat) :=
  apart (sp-80) 10 l.src l.len ∧ apart (sp-80) 10 l.tmp l.len ∧ apart (sp-80) 10 l.hist l.bins

theorem frame_safe (k : Kernel) (c : CPU) (tmp hist : Nat)
    (sep : separation (layout c tmp hist (plan k (input c))) c.sp) :
    loadRange (runHeap k c tmp hist) (c.sp-80) 10 = loadRange (enter c) (c.sp-80) 10 := by
  unfold separation apart at sep
  funext i
  simp only [loadRange, clip, runHeap, (installed k c tmp hist c.reg c.reg).1]
  split
  · apply untouched
    unfold Outside
    omega
  · rfl

def Normal (k : Kernel) (c : CPU) (tmp hist : Nat) :=
  80 ≤ c.sp ∧ c.sp ≤ M ∧ c.sp%16 = 0 ∧ c.reg 1*8 < 2^63 ∧
  (∀ x ∈ input c, x < M) ∧ apart (c.sp-80) 10 (c.reg 0) (c.reg 1) ∧
  (2 ≤ c.reg 1 → let l := layout c tmp hist (plan k (input c))
                 l.Valid ∧ separation l c.sp)

theorem returns (k : Kernel) (valid : k.Valid) (c : CPU) (tmp hist : Nat)
    (volatile : Buffer) (scratch : Nat → Buffer) (pre : Normal k c tmp hist) :
    ∃ r, executeSort k c tmp hist volatile = .returned r ∧
      preserved c r.cpu ∧ r.pc = c.reg 30 ∧
      array r.cpu.mem (c.reg 0) (c.reg 1) = runtimeSort (input c) scratch := by
  obtain ⟨sp, _, _, size, keys, stack, alloc⟩ := pre
  unfold executeSort
  split
  · rename_i short
    have keep := restore_ok c (enter c) c.reg sp rfl
    refine ⟨_, rfl, keep, keep.2 30 (by decide) (by decide), ?_⟩
    rw [runtimeSort, if_pos (by simpa [input, array] using short)]
    apply List.ext_getElem (by simp [input, array])
    intro i hi _
    simp [array] at hi
    simp only [input, array, List.getElem_ofFn, restore, enter, storeRange]
    unfold apart at stack
    rw [if_neg (by omega)]
  · rename_i big
    obtain ⟨ok, sep⟩ := alloc (by omega)
    have t : tmp ≠ 0 := ok.2.1.1
    have h : hist ≠ 0 := ok.2.2.1.1
    have keep := restore_ok c _ volatile sp (frame_safe k c tmp hist sep)
    dsimp only
    rw [if_neg t, if_neg h]
    exact ⟨_, rfl, keep, keep.2 30 (by decide) (by decide),
      heap_result k c tmp hist scratch valid (by omega) size keys stack ok⟩


/-- Ownership protocol for the two fresh allocations. Only the live
    histogram may be cleared. Both regions must be released on return. -/
inductive Owned where
  | empty | temporary | both
  deriving DecidableEq

def protocol (l : Layout) : Owned → List Call → Bool
  | state, [] => state == .empty
  | .empty, .malloc bytes :: rest =>
    bytes == l.len*8 && protocol l .temporary rest
  | .temporary, .calloc count bytes :: rest =>
    count == 1 && bytes == l.bins*8 && protocol l .both rest
  | .both, .bzero ptr bytes :: rest =>
    ptr == l.hist && bytes == l.bins*8 && protocol l .both rest
  | .both, .free ptr :: rest => ptr == l.hist && protocol l .temporary rest
  | .temporary, .free ptr :: rest => ptr == l.tmp && protocol l .empty rest
  | _, _ => false

theorem cleanup_ok (l : Layout) (i : Nat) :
    protocol l .both (List.replicate i (.bzero l.hist (l.bins*8)) ++ [.free l.hist,.free l.tmp]) =
      true := by
  induction i with
  | zero => simp [protocol]
  | succ i ih => simp [List.replicate_succ, protocol, ih]

theorem releases (k : Kernel) (c : CPU) (tmp hist : Nat) (volatile : Buffer) (r : Exit)
    (ret : executeSort k c tmp hist volatile = .returned r) :
    protocol (layout c tmp hist (plan k (input c))) .empty r.calls = true := by
  unfold executeSort at ret
  dsimp only at ret
  split at ret
  · cases ret; rfl
  · split at ret
    · contradiction
    split at ret
    · contradiction
    cases ret
    let l := layout c tmp hist (plan k (input c))
    change protocol l .empty (.malloc (l.len*8) :: .calloc 1 (l.bins*8) ::
      cleanup (plan k (input c)) tmp hist) = true
    rw [protocol, protocol]
    simp only [beq_self_eq_true, Bool.true_and]
    exact cleanup_ok l _

theorem malloc_failed (k : Kernel) (c : CPU) (hist : Nat) (volatile : Buffer)
    (big : 2 ≤ c.reg 1) :
    executeSort k c 0 hist volatile = .trap [.malloc (c.reg 1*8)] := by
  simp [executeSort, Nat.not_lt.mpr big]

theorem calloc_failed (k : Kernel) (c : CPU) (tmp : Nat) (volatile : Buffer)
    (big : 2 ≤ c.reg 1) (allocated : tmp ≠ 0) :
    executeSort k c tmp 0 volatile =
    .trap [.malloc (c.reg 1*8),.calloc 1 ((plan k (input c)).bins*8)] := by
  simp [executeSort, Nat.not_lt.mpr big, allocated]

theorem noninterference (k : Kernel) (c : CPU) (tmp hist : Nat) (volatile : Buffer) (r : Exit)
    (ret : executeSort k c tmp hist volatile = .returned r)
    (a : Nat) (ext : Outside (layout c tmp hist (plan k (input c))) a)
    (stack : a < c.sp-80 ∨ c.sp ≤ a) (sp : 80 ≤ c.sp) : r.cpu.mem a = c.mem a := by
  have keep : enter c a = c.mem a := by unfold enter storeRange; rw [if_neg (by omega)]
  unfold executeSort at ret
  dsimp only at ret
  split at ret
  · cases ret; exact keep
  · split at ret
    · contradiction
    split at ret
    · contradiction
    cases ret
    simp only [restore, runHeap, (installed k c tmp hist c.reg c.reg).1]
    exact (untouched _ _ _ _ _ _ _ ext).trans keep

end A64.Data
