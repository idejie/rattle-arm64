import A64CountStep
namespace A64.ISA.Count
open A64.Data Radix

/-- Record the actual address operands before each histogram load or store. -/
def accesses (xs : Buffer) (m : Word) : List Ins → Frame → List (Nat × Bool)
  | [], _ => []
  | op::ops, f =>
    let tail := accesses xs m ops (stepData xs m f op)
    match op with
    | .hist _ _ a b => (f.1 a,b)::tail
    | _ => tail

def safeAddr (bins : Nat) (x : Nat × Bool) :=
  index x.1 x.2 < bins ∧ offset x.1 x.2 = index x.1 x.2 * 8

def expected (stage : Nat) (m : Word) (x : Nat) : Nat × Bool :=
  let y := (BitVec.ofNat 64 x &&& m).toNat
  match stage with
  | 5 => (x / 2^52 % 2^12 / 8 % 2^9 * 8,true)
  | 7 => (y / 2^29 % 2^35 / 8 % 2^32 * 8,true)
  | i => (digit i m x,false)

theorem expected_safe (i : Nat) (m : Word) (x bins : Nat) (fits : digit i m x < bins) :
    safeAddr bins (expected i m x) := by
  by_cases a : i = 5
  · subst i; simpa [safeAddr,index,offset,expected,digit] using fits
  by_cases b : i = 7
  · subst i; simpa [safeAddr,index,offset,expected,digit] using fits
  unfold expected
  split <;> first | contradiction | exact ⟨fits,rfl⟩

def logSpec (i n : Nat) (xs : Buffer) (m : Word) :=
  (List.range n).flatMap fun j => [expected i m (xs j),expected i m (xs j)]

def logCorrect (i n : Nat) (ops : List Ins) :=
  ∀ (xs : Buffer) (m : Word) (f : Frame), accesses xs m ops f = logSpec i n xs m

def postOk : Bool → List Ins → Bool
  | _, [] => true
  | fresh, op::ops => (!post op || fresh) && postOk (fresh && !post op) ops

theorem body (l : Layout) (xs : Buffer) (m : Word) (n : Nat) (r : Buffer)
    (c : Setup l xs m n r) (ops : List Ins) (s : S) (f : Frame) (ptr : Nat)
    (h : Match l xs m n r ptr s f) (ok : ops.all (legal n) = true)
    (safe : ∀ x ∈ accesses xs m ops f, safeAddr l.bins x)
    (lo : ops.any usesLow = true → r 26 = m.toNat % 2^32)
    (fresh : Bool) (start : fresh = true → ptr = l.src) (postok : postOk fresh ops = true) :
    Match l xs m n r (if ops.any post then l.src+8 else ptr)
      ((ops.map (lower n)).foldl applyOp s) (ops.foldl (stepData xs m) f) := by
  induction ops generalizing s f ptr fresh with
  | nil => exact h
  | cons op ops ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    simp only [postOk,Bool.and_eq_true] at postok
    have rest : access l.bins f op ∧
        ∀ x ∈ accesses xs m ops (stepData xs m f op), safeAddr l.bins x := by
      cases op <;> simp [accesses,access,safeAddr] at safe ⊢ <;> exact safe
    have first : post op = true → ptr = l.src := by
      intro e; exact start (by simpa [e] using postok.1)
    have next := one c h op ok.1 (fun e => lo (by simp [e])) first rest.1
    have aux := ih _ _ _ next ok.2 rest.2 (fun e => lo (by simp [e])) _ (by
      intro a; simp at a; simp [a.2,start a.1]) postok.2
    simp only [List.map_cons,List.foldl_cons,List.any_cons]
    by_cases b : post op = true <;> by_cases d : ops.any post = true <;> simpa only [b,d,
      Bool.or_eq_true,if_pos,if_neg,or_true,true_or,or_self] using aux

theorem pc_free (op : Ins) (n : Nat) (s : S) (a : Nat) (ok : legal n op = true) :
    applyOp {s with pc := a} (lower n op) =
      {applyOp s (lower n op) with pc := (a+4)%M} := by
  cases op <;> simp only [lower]
  case out => contradiction
  all_goals try split
  all_goals simp [applyOp,S.base,S.get,S.read,S.write,S.ptr,S.put]
  all_goals repeat' split
  all_goals first | rfl | simp

theorem unpad (ops : List Op) (n : Nat) (data : List Ins) (s : S)
    (ok : data.all (legal n) = true) (small : s.pc < M) (eq : padded ops = data.map (lower n)) :
    ops.foldl applyOp s =
      withPC ((data.map (lower n)).foldl applyOp s) (bump s.pc ops.length) := by
  have h := pad_general ops s s.pc small (by
    intro op mem u a
    by_cases e : op = .nop
    · subst op; rfl
    have hh : op ∈ padded ops := List.mem_filter.mpr ⟨mem,by simp [e]⟩
    rw [eq] at hh
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hh
    exact pc_free _ _ _ _ (List.all_eq_true.mp ok i hi))
  rw [eq] at h
  exact h
end A64.ISA.Count
