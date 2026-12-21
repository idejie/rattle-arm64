import A64Blocks
namespace A64.ISA
open A64.Data

structure Image where
  start : Nat
  words : Array Nat
  malloc : Nat
  calloc : Nat
  clear : Nat
  free : Nat

def fetch (img : Image) (pc : Nat) : Option Nat :=
  if pc < img.start || (pc-img.start)%4 != 0 then none
  else img.words[(pc-img.start)/4]?

structure Env where
  tmp : Nat
  hist : Nat
  volatile : Nat → Nat := fun _ => 0

def zero (s : S) (ptr bytes : Nat) : Option S := do
  guard (bytes%8 == 0 && bytes ≤ 65536*8 && ptr + bytes ≤ M)
  return (List.range (bytes/8)).foldl (fun st i => st.write (ptr+i*8) 0) s

def invoke (e : Env) (s : S) (call : Call) : Option S := do
  let link := s.get 30
  let regs := (List.range 18).foldl (fun b i => b.insert i (e.volatile i % M)) s.x
  let r := {s with x := regs, pc := link, calls := call :: s.calls, flags := {}}
  match call with
  | .malloc _ => return r.put 0 e.tmp
  | .calloc count bytes =>
    if e.hist = 0 then return r.put 0 0
    zero (r.put 0 e.hist) e.hist (count*bytes)
  | .bzero p bytes => zero r p bytes
  | .free _ => return r

def program (img : Image) (e : Env) : Program where
  fetch := fetch img
  stub := fun pc =>
    if pc = img.malloc then some fun s => invoke e s (.malloc (s.get 0))
    else if pc = img.calloc then some fun s => invoke e s (.calloc (s.get 0) (s.get 1))
    else if pc = img.clear then some fun s => invoke e s (.bzero (s.get 0) (s.get 1))
    else if pc = img.free then some fun s => invoke e s (.free (s.get 0))
    else none

/-- A budget limits the executable checker only. Never treat exhaustion
    or a decoder failure as a successful proof. -/
def run (p : Program) (exitPC : Nat) : Nat → S → Option S
  | 0, _ => none
  | n+1, s =>
    if s.trap || s.pc == exitPC then some s
    else match block p 64 s.pc with
    | some ops => run p exitPC n (ops.foldl applyOp s)
    | none => match step p s with
      | none => none
      | some u => run p exitPC n u

theorem run_path (p : Program) (pc fuel : Nat) (s t : S) (ok : run p pc fuel s = some t) :
    Path p s t := by
  induction fuel generalizing s with
  | zero => simp [run] at ok
  | succ n ih =>
    rw [run] at ok
    split at ok
    · cases ok; exact .done _
    · rename_i h
      simp at h
      split at ok
      · exact .chunk h.1 (by assumption) (ih _ ok)
      · split at ok
        · contradiction
        · exact .external (by assumption) (ih _ ok)

/-- A caller continuation must lie outside both the text and the runtime stubs.
    Otherwise the entry PC itself could pass as a zero-step return. -/
def toCaller (p : Program) (fuel : Nat) (s : S) : Option S :=
  let lr := s.get 30
  if lr ≥ M || lr % 4 != 0 || (p.fetch lr).isSome || (p.stub lr).isSome then none
  else run p lr fuel s

theorem caller_path (p : Program) (fuel : Nat) (s t : S) (ok : toCaller p fuel s = some t) :
    Path p s t := by
  unfold toCaller at ok
  dsimp only at ok
  split at ok
  · contradiction
  · exact run_path _ _ _ _ _ ok

def project (s : S) : CPU := ⟨s.get,s.sp,s.read⟩

def agrees (s t : S) (r : Exit) : Bool :=
  !t.trap && t.pc == r.pc && t.sp == r.cpu.sp && t.calls.reverse == r.calls &&
    (List.range' 19 11).all (fun j => t.get j == r.cpu.reg j) &&
    array t.read (s.get 0) (s.get 1) == array r.cpu.mem (s.get 0) (s.get 1)

def validate (p : Program) (k : Kernel) (e : Env) (fuel : Nat) (s : S) : Bool :=
  match toCaller p fuel s, executeSort k (project s) e.tmp e.hist e.volatile with
  | some t, .returned r => agrees s t r
  | _, _ => false

theorem validate_sound (p : Program) (k : Kernel) (e : Env) (fuel : Nat) (s : S)
    (valid : k.Valid) (pre : Normal k (project s) e.tmp e.hist)
    (ok : validate p k e fuel s = true) (scratch : Nat → Radix.Buffer) :
    ∃ n t, steps p n s = some t ∧ t.trap = false ∧ t.pc = s.get 30 ∧ t.sp = s.sp ∧
      (∀ j, 19 ≤ j → j ≤ 29 → t.get j = s.get j) ∧
      array t.read (s.get 0) (s.get 1) = Radix.runtimeSort (input (project s)) scratch ∧
      protocol (layout (project s) e.tmp e.hist (plan k (input (project s)))) .empty t.calls.reverse = true := by
  obtain ⟨r,ret,keep,pc,sorted⟩ := returns k valid _ _ _ e.volatile scratch pre
  unfold validate at ok
  rw [ret] at ok
  cases hr : toCaller p fuel s with
  | none => simp [hr] at ok
  | some t =>
    obtain ⟨n,hn⟩ := path_sound _ _ _ (caller_path _ _ _ _ hr)
    simp only [hr, agrees, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
      List.all_eq_true] at ok
    obtain ⟨⟨⟨⟨⟨trap,link⟩,sp⟩,calls⟩,regs⟩,arr⟩ := ok
    refine ⟨n,t,hn,trap,link.trans pc,sp.trans keep.1,?_,arr.trans sorted,?_⟩
    · intro j lo hi
      exact (regs j (by rw [List.mem_range']; exact ⟨j-19, by omega, by omega⟩)).trans (keep.2 j lo (by omega))
    · rw [calls]; exact releases _ _ _ _ _ _ ret
end A64.ISA
