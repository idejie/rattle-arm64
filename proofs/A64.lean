import Closure

/- A64 integer semantics for the binary-search window. Registers and addresses
   are unsigned natural numbers reduced modulo 2^64. Loads read an aligned word
   from an abstract immutable memory. Control flow is supplied by the CFG. -/
namespace A64

abbrev M : Nat := 2^64
abbrev Regs := Nat → Nat
abbrev Memory := Nat → Nat

inductive Op where
  | lsr (dst src amount : Nat)
  | add (dst a b : Nat)
  | sub (dst a b : Nat)
  | load (dst ptr idx : Nat)
  | cmp (a b : Nat)
  | cmpImm (a imm : Nat)
  | selectHi (dst a b : Nat)
  | readOffset (dst ptr idx : Nat)
  | storeOffset (src ptr idx : Nat)
  | addImm (dst src imm : Nat)
  | pairPrev (low high ptr : Nat)
  | subsImm (dst a imm : Nat)
  | branchEQ
  | branchNE
  | rotate (dst src amount : Nat)
  | pack (dst low high amount : Nat)
  deriving DecidableEq, Repr

def decode (w : Nat) : Option Op :=
  let d := w % 32
  let a := w / 32 % 32
  let b := w / 65536 % 32
  let k := w / 1024 % 64
  if w ≥ 2^32 then none
  else if w &&& 0xffc0fc00 == 0xd340fc00 then some (.lsr d a (w / 65536 % 64))
  else if w &&& 0xffe0fc00 == 0x8b000000 then some (.add d a b)
  else if w &&& 0xffe0fc00 == 0xcb000000 then some (.sub d a b)
  else if w &&& 0xffe0fc00 == 0xf8607800 then some (.load d a b)
  else if w &&& 0xffe0fc1f == 0xeb00001f then some (.cmp a b)
  else if w &&& 0xffc0001f == 0xf100001f then some (.cmpImm a (w / 1024 % 4096))
  else if w &&& 0xffe0fc00 == 0x9a808000 then some (.selectHi d a b)
  else if w &&& 0xffe0fc00 == 0xf8606800 then some (.readOffset d a b)
  else if w &&& 0xffe0fc00 == 0xf8206800 then some (.storeOffset d a b)
  else if w &&& 0xffc00000 == 0x91000000 then some (.addImm d a (w / 1024 % 4096))
  else if w &&& 0xffc0001f == 0xf140001f then some (.cmpImm a (w / 1024 % 4096 * 4096))
  else if w &&& 0xffff8000 == 0xa97f8000 then some (.pairPrev d (w / 1024 % 32) a)
  else if w &&& 0xffc00000 == 0xf1000000 then some (.subsImm d a (w / 1024 % 4096))
  else if w &&& 0xff00001f == 0x54000000 then some .branchEQ
  else if w &&& 0xff00001f == 0x54000001 then some .branchNE
  else if w &&& 0xffe00000 == 0x93c00000 && a == b then some (.rotate d a k)
  else if w &&& 0xffe00000 == 0xaa000000 then some (.pack d a b k)
  else none

structure State where
  r : Regs
  hi : Bool := false
  eq : Bool := false
  back : Bool := false
  ram : Memory := fun _ => 0

def write (s : State) (d v : Nat) : State :=
  {s with r := fun i => if i = d then v % M else s.r i}

def compareU (s : State) (a b : Nat) : State :=
  {s with hi := decide (b < a), eq := decide (a = b)}

def step (mem : Memory) (s : State) : Op → State
  | .lsr d a k => write s d (s.r a / 2^k)
  | .add d a b => write s d (s.r a + s.r b)
  | .sub d a b => write s d (s.r a + M - s.r b)
  | .load d p i => write s d (mem ((s.r p + s.r i * 8) % M))
  | .cmp a b => compareU s (s.r a) (s.r b)
  | .cmpImm a b => compareU s (s.r a) b
  | .selectHi d a b => write s d (if s.hi then s.r a else s.r b)
  | .readOffset d p i => write s d (s.ram ((s.r p + s.r i) % M))
  | .storeOffset a p i => {s with ram := Radix.put s.ram ((s.r p + s.r i) % M) (s.r a)}
  | .addImm d a k => write s d (s.r a + k)
  | .pairPrev lo hi ptr =>
    write (write s lo (mem ((s.r ptr + M - 8) % M))) hi (mem (s.r ptr))
  | .subsImm d a imm => write (compareU s (s.r a) imm) d (s.r a + M - imm)
  | .branchEQ => {s with back := s.eq}
  | .branchNE => {s with back := !s.eq}
  | .rotate d a k => write s d (s.r a / 2^k ||| (s.r a % 2^k) * 2^(64-k))
  | .pack d a b k => write s d (s.r a ||| s.r b * 2^k)

def body : List Op := [.lsr 12 11 1, .add 13 12 10, .load 14 19 13, .cmp 14 9,
  .selectHi 10 10 13, .sub 11 11 12, .cmpImm 11 1, .branchNE]

def finish : List Op := [.load 11 19 10, .cmp 11 9]

def run (loop last : List Op) (mem : Memory) : Nat → State → Bool → Bool
  | 0, _, _ => false
  | fuel+1, s, again =>
    if again then
      let t := loop.foldl (step mem) s
      run loop last mem fuel t t.back
    else (last.foldl (step mem) s).eq

def Window (mem : Memory) (s : State) (key : Nat) (xs : List Nat) : Prop :=
  s.r 9 = key ∧ s.r 11 = xs.length ∧ s.r 10 + xs.length < M ∧
  ∀ i (h : i < xs.length), mem ((s.r 19 + (s.r 10 + i) * 8) % M) % M = xs[i]

theorem transition (mem : Memory) (s : State) (key : Nat) (xs : List Nat)
    (h : Window mem s key xs) (large : 2 ≤ xs.length) :
    let m := xs.length / 2
    let t := body.foldl (step mem) s
    t.r 9 = key ∧ t.r 19 = s.r 19 ∧ t.r 11 = xs.length - m ∧
    t.back = decide (xs.length - m ≠ 1) ∧
    t.r 10 = if xs[m]'(by dsimp [m]; omega) ≤ key then s.r 10 + m else s.r 10 := by
  obtain ⟨hk, hn, cap, read⟩ := h
  have half : xs.length/2 < xs.length := by omega
  have h1 : xs.length/2 < M := by omega
  have h2 : s.r 10 + xs.length/2 < M := by omega
  have h3 : s.r 10 < M := by omega
  have h4 : xs.length - xs.length/2 < M := by omega
  have diff : xs.length + M - xs.length/2 = xs.length - xs.length/2 + M := by omega
  simp [body, step, write, compareU, hk, hn, Nat.mod_eq_of_lt h1,
    Nat.add_comm (xs.length / 2) (s.r 10), Nat.mod_eq_of_lt h2, read _ half,
    diff, Nat.mod_eq_of_lt h4]
  split <;> split <;> first | exact Nat.mod_eq_of_lt h3 | exact Nat.mod_eq_of_lt h2 | omega

theorem run_eq (mem : Memory) (key fuel : Nat) (xs : List Nat) (s : State)
    (h : Window mem s key xs) (positive : 0 < xs.length) (cap : xs.length ≤ fuel) :
    run body finish mem fuel s (decide (xs.length ≠ 1)) = Closure.search key fuel xs := by
  induction fuel generalizing xs s with
  | zero => omega
  | succ fuel ih =>
    rw [Closure.search]
    split
    · rename_i small
      match xs with
      | [] => simp at positive
      | [x] =>
        have read := h.2.2.2 0 (by simp)
        simp at read
        simp [run, finish, step, write, compareU, h.1, read]
        apply Bool.eq_iff_iff.mpr; simp
      | _::_::_ => simp at small; omega
    · rename_i large
      obtain ⟨hk,hp,hn,hback,hbase⟩ := transition mem s key xs h (by omega)
      have go : decide (xs.length ≠ 1) = true := by simp; omega
      rw [go, run, if_pos rfl]
      dsimp only
      rw [hback]
      split
      · rename_i right
        rw [if_pos right] at hbase
        rw [← List.length_drop (l := xs) (i := xs.length/2)]
        apply ih _ _ _ (by simp; omega) (by simp; omega)
        refine ⟨hk, by rw [hn, List.length_drop], ?_, ?_⟩
        · have := h.2.2.1
          rw [hbase, List.length_drop]
          omega
        · intro i hi
          rw [List.getElem_drop, hp, hbase, Nat.add_assoc]
          exact h.2.2.2 _ _
      · rename_i left
        rw [if_neg left] at hbase
        have len : (xs.take (xs.length - xs.length/2)).length = xs.length - xs.length/2 := by
          rw [List.length_take]; omega
        conv => lhs; rw [← len]
        apply ih _ _ _ (by rw [len]; omega) (by rw [len]; omega)
        refine ⟨hk, by rw [hn, len], ?_, ?_⟩
        · have := h.2.2.1
          rw [hbase, len]
          omega
        · intro i hi
          rw [List.getElem_take, hp, hbase]
          exact h.2.2.2 _ _

/-- Memory addresses are byte offsets relative to the key buffer. -/
def lookup (loop last : List Op) (keys : List Nat) (key : Nat) : Bool :=
  let mem : Memory := fun offset => keys[offset / 8]?.getD 0
  let s : State := {r := fun i => if i = 9 then key else if i = 11 then keys.length else 0}
  run loop last mem keys.length s (decide (keys.length ≠ 1))

theorem lookup_eq (keys : List Nat) (key : Nat)
    (size : keys.length * 8 < M) (valid : ∀ x ∈ keys, x < M) :
    lookup body finish keys key = Closure.search key keys.length keys := by
  cases keys with
  | nil => rfl
  | cons x xs =>
    unfold lookup
    apply run_eq _ _ _ _ _ _ (by simp) (Nat.le_refl _)
    refine ⟨rfl, rfl, ?_, ?_⟩
    · simp; simp at size; omega
    · intro i hi
      have bound : i*8 < M := by omega
      have small := valid _ (List.getElem_mem hi)
      simp [Nat.mod_eq_of_lt bound, List.getElem?_eq_getElem hi, Nat.mod_eq_of_lt small]

def rotateEdge (instr : Op) (e : Nat) : Nat :=
  (step (fun _ => 0) {r := fun i => if i = 10 then e else 0} instr).r 9

theorem rotate_eq (e : Nat) (small : e < M) :
    rotateEdge (.rotate 9 10 32) e = Closure.flip e := by
  have h : e / 2^32 < 2^32 := by unfold M at small; omega
  have bound : e % 2^32 * 2^32 + e / 2^32 < M := by unfold M; omega
  change (e / 2^32 ||| (e % 2^32) * 2^32) % M = _
  rw [Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt h, Nat.mul_comm]
  exact Nat.mod_eq_of_lt bound

def packEdge (instr : Op) (dst lo hi : Nat) (a b : Fin (2^32)) : Nat :=
  let s : State := {r := fun i => if i = hi then a.val else if i = lo then b.val else 0}
  (step (fun _ => 0) s instr).r dst

theorem pack_eq (dst lo hi : Nat) (ne : lo ≠ hi) (a b : Fin (2^32)) :
    packEdge (.pack dst lo hi 32) dst lo hi a b = a.val * 2^32 + b.val := by
  simp only [packEdge, step, write, if_true, if_neg ne]
  rw [Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt b.isLt, Nat.mul_comm]
  exact Nat.mod_eq_of_lt (by unfold M; omega)

structure Code where
  ab : Op
  bc : Op
  ca : Op
  flip : Op
  loop : List Op
  last : List Op
  deriving DecidableEq

def expected : Code :=
  ⟨.pack 13 14 13 32, .pack 14 13 14 32, .pack 12 12 13 32, .rotate 9 10 32, body, finish⟩

def buildEdges (code : Code) (ts : List Closure.Triangle) : List Nat :=
  ts.flatMap fun (a,b,c) =>
    [packEdge code.ab 13 14 13 a b, packEdge code.bc 14 13 14 b c, packEdge code.ca 12 12 13 c a]

def validate (code : Code) (keys : List Nat) : Bool :=
  Closure.distinct keys && keys.all fun e =>
    let back := rotateEdge code.flip e
    back != e && lookup code.loop code.last keys back

def checkMesh (code : Code) (scratch : Nat → Radix.Buffer) (n : Nat)
    (ts : List Closure.Triangle) : Bool :=
  (ts.all fun t => decide (t.1.val < n ∧ t.2.1.val < n ∧ t.2.2.val < n)) &&
    validate code (Radix.runtimeSort (buildEdges code ts) scratch)

theorem refine (code : Code) (checked : code = expected)
    (scratch : Nat → Radix.Buffer) (n : Nat) (ts : List Closure.Triangle)
    (cap : ts.length ≤ (2^63-1)/24) :
    checkMesh code scratch n ts = true ↔ Closure.Closed n ts := by
  subst code
  have edges_eq : buildEdges expected ts = Closure.edges ts := by
    simp only [buildEdges, expected, pack_eq _ 14 13 (by decide), pack_eq _ 13 14 (by decide),
      pack_eq _ 12 13 (by decide), Closure.edges]
  have small : ∀ e ∈ Closure.edges ts, e < M := by
    intro e he
    obtain ⟨⟨a,b,c⟩, _, h⟩ := List.mem_flatMap.mp he
    simp at h
    unfold M; omega
  let keys := Radix.runtimeSort (Closure.edges ts) scratch
  have perm := (Radix.runtime_correct _ scratch small).1
  have safe := (Closure.checked_closure scratch n ts cap).1.1
  have size : keys.length * 8 < M := by unfold keys; rw [perm.length_eq]; unfold M; omega
  have valid : ∀ e ∈ keys, e < M := fun e he => small e (perm.mem_iff.mp he)
  have same : validate expected keys = Closure.validate keys := by
    apply Bool.eq_iff_iff.mpr
    simp only [validate, Closure.validate, Bool.and_eq_true, List.all_eq_true, expected]
    exact and_congr_right fun _ => forall_congr' fun e => forall_congr' fun he => by
      rw [rotate_eq e (valid e he), lookup_eq _ _ size valid]
  rw [← Closure.isClosed_iff scratch, checkMesh, edges_eq, same]
  rfl


/-- A branch displacement is measured in instructions from the emitting PC. -/
def branchTarget (pc imm bits : Nat) : Nat :=
  if imm < 2^(bits-1) then (pc + 4*imm) % M
  else (pc + M - 4*(2^bits - imm)) % M

/-- Follow the taken duplicate edge through padding and direct jumps to MOV W20, #0. -/
def rejects (pc : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | (addr,w)::rest =>
    addr == pc && pc % 4 == 0 && pc < M &&
    (if w == 0xd503201f then rejects (pc+4) rest
     else if w / 2^26 == 5 then rejects (branchTarget pc (w % 2^26) 26) rest
     else rest.isEmpty && w == 0x52800014)

/-- Validate the instruction stream for a single conditional back edge.
    Direct B and NOP may bridge blocks. Ignore neither their targets nor PCs. -/
def trace (exitPath : List (Nat × Nat)) (start pc : Nat) : List (Nat × Nat) → Option (List Op)
  | [] => none
  | (addr,w)::rest => do
    guard (addr == pc && pc % 4 == 0 && pc < M && w < 2^32)
    if w == 0xd503201f then
      trace exitPath start (pc+4) rest
    else if w / 2^26 == 5 then
      trace exitPath start (branchTarget pc (w % 2^26) 26) rest
    else
      let instr ← decode w
      if instr == .branchNE then
        guard (rest.isEmpty && branchTarget pc (w / 32 % 2^19) 19 == start)
        return [instr]
      else
        if instr == .branchEQ then
          guard (rejects (branchTarget pc (w / 32 % 2^19) 19) exitPath)
        return instr :: (← trace exitPath start (pc+4) rest)

def decodeLoopWithExit (exitPath words : List (Nat × Nat)) : Option (List Op) :=
  match words with
  | [] => none
  | (pc,_)::_ => trace exitPath pc pc words

def decodeLoop := decodeLoopWithExit []
end A64
