import A64Series
namespace A64.ISA.Pass
open A64.Data Radix Count

structure Loops where
  mask : Mask.Code
  boot : Boot
  sparse : Route
  full : Route
  long : Series
  short : Series

def Loops.Valid (img : Image) (e : Env) (g : Loops) :=
  g.mask.Valid (program img e) ∧ g.boot.Valid img g.mask g.sparse g.full ∧
  Sequence img (program img e) 0 g.sparse g.long ∧ g.long.length = 5 ∧
  Sequence img (program img e) 6 g.full g.short ∧ g.short.length = 1

def Loops.first (g : Loops) (xs : List Nat) := pickRoute g.sparse g.full xs
def Loops.rest (g : Loops) (xs : List Nat) := if dense xs then g.short else g.long

def Loops.steps (g : Loops) (xs : List Nat) :=
  maskCost g.mask xs.length + g.boot.cost (dense xs) (g.first xs) xs.length +
    cost xs.length (numBins xs) (g.first xs) (g.rest xs)

def Loops.exit (g : Loops) (xs : List Nat) := stop xs.length (g.first xs) (g.rest xs)

theorem location (src dst : Nat) (rest : Series) (h : rest.length = 5 ∨ rest.length = 1) :
    output src dst rest = src := by
  have aux (a b : Nat) (xs : Series) :
      output a b xs = if xs.length%2 = 1 then a else b := by
    induction xs generalizing a b with
    | nil => rfl
    | cons x xs ih =>
      rw [output,ih,List.length_cons];split <;> split <;> first | rfl | omega
  rw [aux,if_pos (by omega)]

/-- All passes, including the short branches and runtime calls between
    loops. This ends at the physical exit of the last scatter. -/
theorem loops_frame (img : Image) (e : Env) (g : Loops) (v : g.Valid img e)
    {l : Count.Layout} (z : Scatter.Target l) (xs : List Nat) (s : S)
    (pre : InputState z e xs s) (init : MaskEntry g.mask xs s)
    (large : 2 ≤ xs.length) (scratch : Nat → Buffer) :
    ∃ t, ISA.steps (program img e) (g.steps xs) s = some t ∧ t.pc = g.exit xs ∧
      t.trap = false ∧ t.get 20 = z.dst ∧ t.get 21 = l.hist ∧
      Control s t (resets l.hist l.bins (g.rest xs).length ++ allocations xs s) ∧
      (∀ a, Protected z a → t.ram.get a = l.original.get a) ∧
      array t.read l.src l.len = runtimeSort xs scratch := by
  obtain ⟨mc,boot,sp,lenS,de,lenD⟩ := v
  obtain ⟨u,path,ctrl,entry⟩ := pipeline img e g.boot g.mask g.sparse g.full boot
    (sequence_head sp).1 (sequence_head de).1 mc z xs s pre init
  have len := pre.len
  have bins := pre.bins
  have maxBins : l.bins ≤ 65536 := by
    rw [← bins];unfold numBins;split;next h => have := dense_cap xs h;omega
    decide
  have shape : (g.rest xs).length = 5 ∨ (g.rest xs).length = 1 := by
    unfold Loops.rest;split <;> simp [lenS,lenD]
  have all : ∃ t, ISA.steps (program img e)
      (cost l.len l.bins (g.first xs) (g.rest xs)) u = some t ∧
      t.pc = stop l.len (g.first xs) (g.rest xs) ∧ t.trap = false ∧
      SafeRegs u t ∧ t.sp = u.sp ∧
      t.calls = resets l.hist l.bins (g.rest xs).length ++ u.calls ∧
      (∀ a, Protected z a → t.ram.get a = l.original.get a) ∧ array t.read (output l.src z.dst (g.rest xs)) l.len = runtimeSort xs scratch := by
    simp only [Loops.first,Loops.rest,pickRoute,runtimeSort,if_neg (show ¬ xs.length < 2 by omega)]
    unfold pickRoute at entry
    by_cases mode : dense xs = true
    · simp only [if_pos mode] at entry ⊢
      have ends (n : Nat) (eq : n = 2) :
          countingPasses (denseKey xs) (2^32) xs scratch 2 =
            countingPasses (denseKey xs) (2^32) xs scratch n := by rw [eq]
      rw [ends (0+g.short.length+1) (by omega)]
      refine series_run img e xs (active xs) (denseKey xs) (2^32) 6 (by decide) pre.words
        scratch g.short 0 g.full de z u entry maxBins ?_
      intro j _ hi x _
      have eq : denseBins xs = l.bins := by
        rw [← bins,numBins,if_pos mode,top,peak_eq];rfl
      rw [← eq,active,if_pos mode]
      rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
      · exact ⟨by simp [digit,denseKey,unionMask],by simpa using (dense_fits xs x).1⟩
      · exact ⟨by simp only [digit,denseKey,unionMask];omega,by simpa using (dense_fits xs x).2⟩
    · simp only [if_neg mode] at entry ⊢
      rw [← show 0+g.long.length+1 = 6 by omega]
      refine series_run img e xs (active xs) id (2^11) 0 (by decide) pre.words
        scratch g.long 0 g.sparse sp z u entry maxBins ?_
      intro j _ hi x hx
      rw [← bins,numBins,if_neg mode]
      refine ⟨?_,Nat.mod_lt _ (by decide)⟩
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with
        rfl|rfl|rfl|rfl|rfl|rfl <;> first | rfl | (simp [digit,M] at hx ⊢;omega)
  obtain ⟨t,last,exit,ok,keep,stack,calls,frame,arr⟩ := all
  rw [location _ _ _ shape] at arr
  have addr := entry.dst
  have reg : Scatter.dest (pickRoute g.sparse g.full xs).store.stage = 20 := by
    unfold pickRoute;split
    · rw [sequence_store de];rfl
    · rw [sequence_store sp];rfl
  rw [reg] at addr
  refine ⟨t,?_,by rw [Loops.exit,len];exact exit,ok,(keep 20 (by decide) (by decide)).trans addr,
    (keep 21 (by decide) (by decide)).trans entry.regs.hist,
    ⟨stack.trans ctrl.sp,by rw [calls,ctrl.callsEq],
      fun j a b => (keep j (by omega) (by omega)).trans (ctrl.keep j a b)⟩,frame,arr⟩
  rw [Loops.steps,steps_add,len,bins]
  rw [show maskCost g.mask l.len = maskCost g.mask xs.length by rw [len],Loops.first,path];exact last

theorem loops_result (img : Image) (e : Env) (g : Loops) (v : g.Valid img e)
    {l : Count.Layout} (z : Scatter.Target l) (xs : List Nat) (s : S)
    (pre : InputState z e xs s) (init : MaskEntry g.mask xs s)
    (large : 2 ≤ xs.length) (scratch : Nat → Buffer) :
    ∃ t, ISA.steps (program img e) (g.steps xs) s = some t ∧ t.pc = g.exit xs ∧
      t.trap = false ∧ array t.read l.src l.len = runtimeSort xs scratch := by
  obtain ⟨t,path,pc,ok,_,_,_,_,arr⟩ := loops_frame img e g v z xs s pre init large scratch
  exact ⟨t,path,pc,ok,arr⟩
end A64.ISA.Pass
