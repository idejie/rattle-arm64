import A64ScatterMem

namespace A64.ISA.Scatter
open Count A64.Data Radix

def dest (stage : Nat) := 20 - stage%2

def expand (stage n : Nat) (op : Ins) : Op :=
  match op with
  | .out d a => .mem d (dest stage) a 8 true false false
  | .pair d e i => if n = 3 then .pair d e 12 (M-16) 2 true false else lower n (.pair d e i)
  | .read d i => if i = 2 then .mem d 12 24 1 false true true else lower n op
  | other => lower n other

def moves : Ins → Bool
  | .read d i => if i = 2 then true else post (.read d i)
  | _ => false

def allowed (n : Nat) (done : Bool) (op : Ins) : Bool :=
  match op with
  | .out d a => decide (scratch n d ∧ scratch n a)
  | .pair d e i => if n = 3 then
      decide (done = false ∧ i = 0 ∧ scratch n d ∧ scratch n e)
    else legal n op
  | .read d i => if i = 2 then decide (done = false ∧ n = 3 ∧ scratch n d)
    else legal n op && (!post op || !done)
  | other => legal n other && (!post other || !done)

def regs (n : Nat) (src : Nat) (r : Buffer) (done : Bool) :=
  if n = 3 ∧ done then put r 12 ((src+16+24)%M) else r

def pointer (n src : Nat) (r : Buffer) (done : Bool) :=
  if n = 1 ∧ done then src+8 else r 9

variable {l : Count.Layout} {z : Target l} {xs : Buffer} {m : Word} {n stage : Nat}
    {r : Buffer} {s : S} {f : Frame} {done : Bool}

structure Config (z : Target l) (xs : Buffer) (m : Word) (stage n : Nat) (r : Buffer)
    : Prop extends Setup l xs m n r where
  dst : r (dest stage) = z.dst
  tail : n = 1 → r 9 = l.src
  triple : n = 3 → r 12 = l.src+16

abbrev StateAt (z : Target l) (xs : Buffer) (m : Word) (n : Nat)
    (r : Buffer) (done : Bool) (s : S) (f : Frame) :=
  Link z xs m n (regs n l.src r done) (pointer n l.src r done) s f

theorem config (c : Config z xs m stage n r) (b : Bank) (flag : Bool) :
    Setup (snapshot l b) xs m n (regs n l.src r flag) := by
  refine ⟨c.enough,c.words,?_,?_,?_⟩
  all_goals unfold regs; split <;> simp [put,snapshot,c.base,c.full]
  all_goals exact c.pair

theorem standard (c : Config z xs m stage n r) (h : StateAt z xs m n r done s f)
    (op : Ins) (ok : legal n op = true) (safe : access l.bins f op)
    (lo : usesLow op = true → r 26 = m.toNat % 2^32)
    (fresh : post op = true → done = false) :
    StateAt z xs m n r (done || post op) (applyOp s (lower n op)) (stepData xs m f op) := by
  have tail (e : post op = true) : n = 1 := by
    cases op <;> simp [post] at e
    rename_i d i
    cases i <;> simp [post] at e
    simp [legal] at ok; exact ok.2
  have same : (stepData xs m f op).2.2 = f.2.2 := by
    cases op <;> try rfl
    case hist store d i b => cases store <;> rfl
    case out => contradiction
  have hh := one (config c _ done) h.core op ok (by
    intro e; unfold regs; split <;> simp [put,lo e]) (by
    intro e
    simp [pointer,snapshot,fresh e,c.tail (tail e)]) safe
  have res := unchanged h.out hh same
  cases e : post op with
  | false => simpa only [e,Bool.or_false,Bool.false_eq_true,if_false] using res
  | true =>
    have eq := tail e
    simpa [StateAt,regs,pointer,eq,e,snapshot] using res

def validAccess (z : Target l) (f : Frame) (op : Ins) :=
  access l.bins f op ∧ match op with
    | .out _ a => f.1 a < z.len
    | _ => True

set_option maxHeartbeats 600000 in
theorem transfer (c : Config z xs m stage n r) (h : StateAt z xs m n r done s f)
    (op : Ins) (ok : allowed n done op = true) (safe : validAccess z f op)
    (lo : usesLow op = true → r 26 = m.toNat % 2^32) :
    StateAt z xs m n r (done || moves op) (applyOp s (expand stage n op)) (stepData xs m f op) := by
  have a := h.core.pc ((s.pc+4)%M)
  have len := c.enough
  have cap := l.bound
  cases op
  case out d i =>
    simp [allowed] at ok
    have hd : dest stage = 19 ∨ dest stage = 20 := by unfold dest; omega
    have p := h.core.keep (dest stage) (by unfold scratch; omega) (by omega)
    have eq : s.get (dest stage) = z.dst := by
      rw [p]; unfold regs; split <;> simp [put,c.dst,show dest stage ≠ 12 by omega]
    have hi : f.1 i < z.len := safe.2
    have next := store (unchanged h.out a rfl) _ hi (f.1 d)
    simp only [expand,moves,Bool.or_false,applyOp,S.base,if_neg (show dest stage ≠ 31 by omega),
      eq,h.core.regs i ok.2,h.core.regs d ok.1,Bool.false_eq_true,if_false,if_true]
    exact next
  case pair d e i =>
    by_cases three : n = 3
    · simp [allowed,three] at ok
      obtain ⟨rfl,rfl,hd,he⟩ := ok
      subst n
      have hp : s.get 12 = l.src+16 := (h.core.keep 12 (by decide) (by decide)).trans (c.triple rfl)
      have addr : (s.get 12+(M-16))%M = l.src := by
        rw [hp,show l.src+16+(M-16) = l.src+M by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
      have k0 := h.core.key 0 (by exact Nat.lt_of_lt_of_le (by decide) len)
      have k1 := h.core.key 1 (by exact Nat.lt_of_lt_of_le (by decide) len)
      simp [snapshot] at k0 k1
      simp [expand,applyOp,S.base,addr,k0,k1,moves]
      exact unchanged h.out ((a.reg d _ hd (c.words 0 (by omega))).reg e _ he (c.words 1 (by omega))) rfl
    · simp only [allowed,if_neg three] at ok
      simp only [expand,if_neg three]
      exact standard c h (.pair d e i) ok safe.1 lo (by simp [post])
  case read d i =>
    by_cases two : i = 2
    · subst i
      simp [allowed] at ok
      obtain ⟨rfl,rfl,hd⟩ := ok
      have hp : s.get 12 = l.src+16 := (h.core.keep 12 (by decide) (by decide)).trans (c.triple rfl)
      have k := h.core.key 2 (by exact Nat.lt_of_lt_of_le (by decide) len)
      simp [snapshot] at k
      simp [expand,applyOp,S.base,hp,k,moves]
      exact unchanged h.out (advance12 (a.reg d _ hd (c.words 2 (by omega))) (l.src+16+24)) rfl
    · simp only [allowed,if_neg two,Bool.and_eq_true] at ok
      simp only [moves,expand,if_neg two]
      exact standard c h _ ok.1 safe.1 lo (by intro e;simpa [e] using ok.2)
  all_goals
    simp [allowed,post] at ok
    exact standard c h _ ok safe.1 lo (by simp [post])
end A64.ISA.Scatter
