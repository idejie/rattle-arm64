import A64CountMem
namespace A64.ISA.Count
open A64.Data Radix

def disp (n i : Nat) := (i*8+M-bias n)%M

/-- Expand exactly the data instructions supported by the count certificate.
    The decoded physical block must match this expansion. -/
def lower (n : Nat) : Ins → Op
  | .read d i => if i = 0 then .mem d 9 8 1 false true true
                  else .mem d 11 16 1 false false true
  | .pair d e i => .pair d e 11 (disp n i) 2 true false
  | .field d a k w => if k = 0 then .mask d a 2047 else .field d a k w
  | .mask d a low => .logic d a (if low then 26 else 23) 0
  | .offset d a w => .mask d a ((2^w-1)*8)
  | .inc d a => .addImm d a 1
  | .hist store d a bytes => .mem d 21 a (if bytes then 1 else 8) true false (!store)
  | .out .. => .brk

def legal (n : Nat) : Ins → Bool
  | .read d i => decide (scratch n d ∧ (i = 0 ∧ n = 1 ∨ i = 4 ∧ n = 5))
  | .pair d e i => decide (scratch n d ∧ scratch n e ∧ i+1 < n ∧ n ≠ 3)
  | .field d a k w => decide (scratch n d ∧ scratch n a ∧ (k = 0 → w = 11) ∧ w ≤ 64)
  | .mask d a _ | .inc d a => decide (scratch n d ∧ scratch n a)
  | .offset d a w => decide (scratch n d ∧ scratch n a ∧ (w = 9 ∨ w = 32))
  | .hist _ d a _ => decide (scratch n d ∧ scratch n a)
  | .out .. => false

def post : Ins → Bool
  | .read _ 0 => true
  | _ => false

def index (x : Nat) (bytes : Bool) := if bytes then x/8 else x
def offset (x : Nat) (bytes : Bool) := x * (if bytes then 1 else 8)

theorem masked (x w : Nat) :
    x &&& ((2^w-1)*8) = x/8 % 2^w * 8 := by
  have bot : (x &&& ((2^w-1)*8)) % 8 = 0 := by
    rw [show 8 = 2^3 by decide,Nat.and_mod_two_pow,Nat.mul_mod_left,Nat.and_zero]
  have top : (x &&& ((2^w-1)*8)) / 8 = x/8 % 2^w := by
    rw [show 8 = 2^3 by decide,Nat.and_div_two_pow,Nat.mul_div_cancel _ (by decide),
      Nat.and_two_pow_sub_one_eq_mod]
  have h := Nat.mod_add_div (x &&& ((2^w-1)*8)) 8
  omega

theorem mask_eq (x : Nat) (m : Word) (h : x < M) (low : Bool) :
    x &&& (if low then m.toNat % 2^32 else m.toNat) =
      let y := (BitVec.ofNat 64 x &&& m).toNat
      if low then y % 2^32 else y := by
  simp only [BitVec.toNat_and,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]
  cases low
  · rfl
  · change x &&& m.toNat % 2^32 = (x &&& m.toNat) % 2^32
    rw [← Nat.and_two_pow_sub_one_eq_mod,← Nat.and_two_pow_sub_one_eq_mod,Nat.and_assoc]

variable {l : Layout} {xs : Buffer} {m : Word} {n : Nat} {r : Buffer}
    {p : Nat} {s : S} {f : Frame}

def access (bins : Nat) (f : Frame) : Ins → Prop
  | .hist _ _ a b => index (f.1 a) b < bins ∧ offset (f.1 a) b = index (f.1 a) b * 8
  | _ => True

set_option maxHeartbeats 900000 in
def usesLow : Ins → Bool
  | .mask _ _ true => true
  | _ => false

theorem one (c : Setup l xs m n r) (h : Match l xs m n r p s f)
    (op : Ins) (ok : legal n op = true)
    (lo : usesLow op = true → r 26 = m.toNat % 2^32)
    (ptr : post op = true → p = l.src) (safe : access l.bins f op) :
    Match l xs m n r (if post op then l.src+8 else p)
      (applyOp s (lower n op)) (stepData xs m f op) := by
  have a := h.pc ((s.pc+4)%M)
  have len := c.enough
  have cap := l.bound
  have base := (h.keep 21 (by unfold scratch; omega) (by decide)).trans c.base
  have pair (hn : n ≠ 1) (bulk : n ≠ 3) := (h.keep 11 (by simp [scratch,hn]) (by decide)).trans (c.pair hn bulk)
  cases op <;> simp only [legal,decide_eq_true_eq] at ok
  case out => contradiction
  case read d i =>
    rcases ok with ⟨hd,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · have hp := h.post.trans (ptr rfl)
      have key := h.key 0 (by omega)
      simp only [Nat.zero_mul,Nat.add_zero] at key
      simp only [lower,applyOp,stepData,post,if_true,if_false,S.base,show (9 = 31) = False by decide,
        hp,key,Nat.mul_one]
      exact (a.reg d _ hd (c.words 0 (by omega))).advance _ (by omega)
    · have key := h.key 4 (by omega)
      have hp := pair (by decide) (by decide)
      simp [bias] at hp
      simp [lower,applyOp,stepData,post,S.base,hp,key]
      exact a.reg d _ hd (c.words 4 (by omega))
  case pair d e i =>
    obtain ⟨hd,he,hi,bulk⟩ := ok
    have hp := pair (by omega) bulk
    have addr : (s.get 11 + disp n i)%M = l.src+i*8 := by
      rw [hp,disp,Nat.add_mod_mod]
      have hb : bias n ≤ M := by unfold bias M; split <;> decide
      rw [show l.src+bias n+(i*8+M-bias n) = l.src+i*8+M by omega,Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    simp only [lower,post,applyOp,stepData,S.base,show (11 = 31) = False by decide,
      if_false,if_true,addr,h.key i (by omega),show l.src+i*8+8 = l.src+(i+1)*8 by omega,
      h.key (i+1) (by omega),show (2 = 1) = False by decide]
    exact (a.reg d _ hd (c.words i (by omega))).reg e _ he (c.words (i+1) (by omega))
  case field d b k w =>
    obtain ⟨hd,hb,hk,hw⟩ := ok
    have small : f.1 b / 2^k % 2^w < M :=
      Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2))) (Nat.pow_le_pow_right (by decide) hw)
    have hh := a.reg d _ hd small
    by_cases eq : k = 0
    · subst k; specialize hk rfl; subst w
      simp [lower,post,applyOp,stepData,h.regs b hb,show ∀ x : Nat, x &&& 2047 = x%2048 from
        fun x => Nat.and_two_pow_sub_one_eq_mod x 11]
      simpa using hh
    · simp only [lower,post,if_neg eq,if_false,applyOp,stepData,h.regs b hb]; exact hh
  case mask d b low =>
    obtain ⟨hd,hb⟩ := ok
    have mask : s.get (if low then 26 else 23) = (if low then m.toNat % 2^32 else m.toNat) := by
      cases low
      · exact (h.keep 23 (by unfold scratch; omega) (by decide)).trans c.full
      · exact (h.keep 26 (by unfold scratch; omega) (by decide)).trans (lo rfl)
    have small := Nat.lt_of_le_of_lt (Nat.and_le_left (m := if low then m.toNat % 2^32 else m.toNat)) (h.small b hb)
    rw [mask_eq _ _ (h.small b hb)] at small
    simp only [lower,post,applyOp,stepData,if_false,h.regs b hb,mask,mask_eq _ _ (h.small b hb)]
    exact a.reg d _ hd small
  case offset d b w =>
    obtain ⟨hd,hb,_⟩ := ok
    have small := Nat.lt_of_le_of_lt (Nat.and_le_left (m := (2^w-1)*8)) (h.small b hb)
    rw [masked] at small
    simp only [lower,post,applyOp,stepData,if_false,h.regs b hb,masked]
    exact a.reg d _ hd small
  case inc d b =>
    obtain ⟨hd,hb⟩ := ok
    have nd : d ≠ 31 := by unfold scratch at hd; omega
    have nb : b ≠ 31 := by unfold scratch at hb; omega
    have hh := a.reg d _ hd (Nat.mod_lt (f.1 b+1) (by decide : 0 < M))
    simp only [lower,post,applyOp,stepData,if_false,S.base,S.ptr,if_neg nd,if_neg nb,h.regs b hb]
    simpa only [S.put,Nat.mod_mod] using hh
  case hist store d b bytes =>
    obtain ⟨hd,hb⟩ := ok
    simp only [access] at safe
    have eq := safe.2
    unfold offset index at eq
    cases store <;> simp only [lower,post,applyOp,stepData,Bool.false_eq_true,if_false,if_true,Bool.not_true,
      Bool.not_false,S.base,show (21 = 31) = False by decide,base,h.regs b hb,h.regs d hd,eq]
    · have load := h.hist _ safe.1; unfold index at load; rw [load]
      exact a.reg d _ hd (h.mem.words _ safe.1)
    · exact a.store _ _ safe.1 (h.small d hd)
end A64.ISA.Count
