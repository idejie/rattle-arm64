import A64Run
namespace A64.ISA

def saveOps : List Op :=
  [.pair 26 25 31 (M-80) 3 false false, .pair 24 23 31 16 2 false false,
   .pair 22 21 31 32 2 false false, .pair 20 19 31 48 2 false false,
   .pair 29 30 31 64 2 false false, .sub 31 1 2 true true]

def restoreOps : List Op :=
  [.pair 29 30 31 64 2 true false, .pair 20 19 31 48 2 true false,
   .pair 22 21 31 32 2 true false, .pair 24 23 31 16 2 true false,
   .pair 26 25 31 80 1 true false]

def bump (pc n : Nat) := (pc + n*4)%M
def padded (ops : List Op) := ops.filter (· != .nop)

def frameOp : Op → Bool
  | .nop | .pair _ _ 31 _ _ _ false | .sub 31 1 2 true true => true
  | _ => false

theorem pc_irrel (s : S) (op : Op) (a : Nat) (h : frameOp op = true) :
    applyOp {s with pc := a} op = {applyOp s op with pc := (a+4)%M} := by
  unfold frameOp at h
  split at h
  · rfl
  · rename_i d e off mode load
    cases load <;> by_cases h₁ : d = 31 <;> by_cases h₂ : e = 31 <;>
      by_cases h₃ : mode = 2 <;> simp [applyOp, S.ptr, S.put, S.write, S.base, S.get,
        S.read, h₁,h₂,h₃]
  · rfl
  · contradiction

theorem pad_general (ops : List Op) (s : S) (pc : Nat) (small : pc < M)
    (h : ∀ op ∈ ops, ∀ (u : S) (a : Nat),
      applyOp {u with pc := a} op = {applyOp u op with pc := (a+4)%M}) :
    ops.foldl applyOp {s with pc := pc} =
    {(padded ops).foldl applyOp s with pc := bump pc ops.length} := by
  induction ops generalizing pc s with
  | nil =>
    simp [padded,bump,Nat.mod_eq_of_lt small]
  | cons x xs ih =>
    have next := ih (if x = .nop then s else applyOp s x) ((pc+4)%M)
      (Nat.mod_lt _ (by decide)) (fun op mem => h _ (List.mem_cons_of_mem _ mem))
    have eq : bump ((pc+4)%M) xs.length = bump pc (x::xs).length := by
      simp [bump, Nat.mod_add_mod, Nat.add_mul]; congr 1; omega
    rw [eq] at next
    rw [List.foldl_cons, h x (by simp) s pc]
    by_cases nop : x = .nop
    · subst x; simpa [padded,applyOp] using next
    · simpa [padded,nop] using next

theorem pad_eq (ops : List Op) (s : S) (pc : Nat) (small : pc < M)
    (h : ∀ op ∈ ops, frameOp op = true) :
    ops.foldl applyOp {s with pc := pc} =
    {(padded ops).foldl applyOp s with pc := bump pc ops.length} := by
  exact pad_general ops s pc small (fun op mem u a => pc_irrel u op a (h op mem))

def gate (s : S) := saveOps.foldl applyOp s
def pop (s : S) := restoreOps.foldl applyOp s

theorem gate_cond (s : S) : (gate s).flags.c = decide (2 ≤ s.get 1) := by rfl
theorem gate_live (s : S) : (gate s).trap = s.trap := by rfl

def spill (s : S) (b : Nat) : Bank :=
  let w := fun (m : Bank) (p i j : Nat) =>
    (m.insert (p%M) (s.get i)).insert ((p+8)%M) (s.get j)
  let a := w s.ram b 26 25
  let a := w a ((b%M+16)%M) 24 23
  let a := w a ((b%M+32)%M) 22 21
  let a := w a ((b%M+48)%M) 20 19
  w a ((b%M+64)%M) 29 30

theorem gate_mem (s : S) : (gate s).ram = spill s ((s.sp+(M-80))%M) := by
  simp [gate, saveOps, applyOp, S.write, S.ptr, S.base, S.put, S.get, spill]

theorem gate_sp (s : S) : (gate s).sp = ((s.sp+(M-80))%M)%M := by rfl

def reloadX (s : S) : Bank :=
  let w := fun (x : Bank) (p i j : Nat) =>
    (x.insert i (s.read p%M)).insert j (s.read (p+8)%M)
  let x := w s.x ((s.sp+64)%M) 29 30
  let x := w x ((s.sp+48)%M) 20 19
  let x := w x ((s.sp+32)%M) 22 21
  let x := w x ((s.sp+16)%M) 24 23
  w x s.sp 26 25

theorem pop_x (s : S) : (pop s).x = reloadX s := by rfl
theorem pop_sp (s : S) : (pop s).sp = ((s.sp+80)%M)%M := by rfl
theorem gate_x (s : S) : (gate s).x = s.x := by rfl

set_option maxHeartbeats 1000000 in
theorem stack_roundtrip (s : S) (base : Nat) (sp : s.sp = base+80) (small : s.sp < M)
    (bounded : ∀ i, s.get i < M) :
    (pop (gate s)).sp = s.sp ∧
    ∀ j, (pop (gate s)).get j = s.get j := by
  have off : (s.sp + (M-80)) % M = base := by
    rw [show s.sp + (M-80) = base + M by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  have add (i : Nat) (hi : i ≤ 80) : (base+i)%M = base+i := Nat.mod_eq_of_lt (by omega)
  have z : base%M = base := Nat.mod_eq_of_lt (by omega)
  have norm (i : Nat) : s.get i % M = s.get i := Nat.mod_eq_of_lt (bounded i)
  constructor
  · rw [pop_sp,gate_sp,off,z,add 80 (by decide),add 80 (by decide),sp]
  have hx := gate_x s
  have hm := gate_mem s
  have hs := gate_sp s
  rw [off] at hm
  rw [off,z] at hs
  generalize gate s = t at hx hm hs ⊢
  intro j
  unfold S.get
  rw [pop_x, reloadX]
  simp only [S.read,hm,hx,hs,spill,z,
    add 8 (by decide),add 16 (by decide),add 24 (by decide),add 32 (by decide),
    add 40 (by decide),add 48 (by decide),add 56 (by decide),add 64 (by decide),
    add 72 (by decide),Nat.add_assoc,Nat.reduceAdd,Bank.retrieve,
    beq_iff_eq,Nat.add_left_cancel_iff,Option.getD_some,norm]
  have normX (i : Nat) (ne : i ≠ 31) : s.x.get i % M = s.x.get i := by
    simpa [S.get, ne] using norm i
  simp [S.get]
  repeat' split
  all_goals first | rfl | (subst j; apply normX; decide) | contradiction
end A64.ISA
