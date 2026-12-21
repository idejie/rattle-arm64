import A64MeshRange
namespace A64.ISA.Mesh
open Closure

def initialCheck : List Op := [.sub 31 12 20 false true]
def firstEdge : List Op :=
  [.logic 11 31 12 1,.plus 12 10 12 2,.pair32 13 14 12,.orShift 13 14 13 32,
   .mem 13 9 (M-8) 1 false false false,.addImm 15 11 1,.sub 31 15 20 false true]
def secondEdge : List Op :=
  [.load32 13 12 8,.orShift 14 13 14 32,.mem 14 9 0 1 false false false,
   .addImm 14 15 1,.sub 31 14 20 false true]
def lastEdge : List Op :=
  [.load32 12 12 0,.orShift 12 12 13 32,.mem 12 9 8 1 false false false,
   .addImm 9 9 24,.addImm 12 14 1,.sub 8 8 1 true false]

structure EdgeCode where
  check : Piece
  ab : Piece
  bc : Piece
  ca : Piece
  fault : Nat

structure EdgeCode.Valid (b : EdgeCode) (p : Program) : Prop where
  check : b.check.Valid p initialCheck [.test b.fault 2]
  ab : b.ab.Valid p firstEdge [.test b.fault 2]
  bc : b.bc.Valid p secondEdge [.test b.fault 2]
  ca : b.ca.Valid p lastEdge [.nonzero b.check.pc 8]
  link₁ : b.check.next = b.ab.pc
  link₂ : b.ab.next = b.bc.pc
  link₃ : b.bc.next = b.ca.pc

def triple (s : S) (a : Nat) (x y z : Nat) :=
  ((s.write a x).write (a+8) y).write (a+16) z

def key (x y : Nat) := x*2^32+y

theorem pack (x y : Nat) (hx : x < 2^32) (hy : y < 2^32) :
    (y ||| x*2^32)%M = key x y := by
  rw [Nat.or_comm,Nat.mul_comm x,← Nat.two_pow_add_eq_or_of_lt hy,Nat.mod_eq_of_lt]
  · simp [key,Nat.mul_comm]
  · unfold M;omega

theorem nonzero_pc (b : Piece) (ops : List Op) (s : S) (pc a : Nat) :
    after b ops (.nonzero pc a) s =
      withPC (ops.foldl applyOp s) (if (ops.foldl applyOp s).get a = 0 then b.next else pc) := by
  simp [after,applyOp,withPC,Piece.next,S.get];split <;> rfl

/-- The loop writes only scratch registers and the next three output words. -/
structure Fixed (s t : S) : Prop where
  live : t.trap = false
  sp : t.sp = s.sp
  calls : t.calls = s.calls
  regs : ∀ i, i < 8 ∨ 15 < i ∨ i = 10 → t.get i = s.get i

theorem Fixed.comp {s t u : S} (h : Fixed s t) (g : Fixed t u) : Fixed s u :=
  ⟨g.live,g.sp.trans h.sp,g.calls.trans h.calls,fun i hi => (g.regs i hi).trans (h.regs i hi)⟩

theorem bound_step (b : EdgeCode) (s : S) (live : s.trap = false) (h : s.get 12 < s.get 20) :
    let t := after b.check initialCheck (.test b.fault 2) s
    t.pc = b.check.next ∧ t.trap = false ∧ t.sp = s.sp ∧ t.calls = s.calls ∧
    t.ram = s.ram ∧ t.x = s.x := by
  simp [S.get] at h
  simp [test_pc,initialCheck,applyOp,cond,cmp,withPC,S.get,S.put,live,Nat.not_le.mpr h]

theorem first_step (b : EdgeCode) (s : S) (live : s.trap = false)
    (i a src x y : Nat) (idx : s.get 12 = i) (ptr : s.get 9 = a+8)
    (srcEq : s.get 10+i*4 = src) (srcCap : src < M)
    (hi : i+1 < s.get 20) (lim : s.get 20 < M)
    (vx : s.word32 src = x) (vy : s.word32 (src+4) = y) :
    let t := after b.ab firstEdge (.test b.fault 2) s
    Fixed s t ∧ t.pc = b.ab.next ∧ t.ram = (s.write a (key x y)).ram ∧
    t.get 8 = s.get 8 ∧ t.get 9 = a+8 ∧ t.get 11 = i ∧ t.get 12 = src ∧
    t.get 14 = y ∧ t.get 15 = i+1 := by
  have hx : x < 2^32 := vx ▸ (show s.word32 src < 2^32 from Nat.mod_lt _ (by decide))
  have hy : y < 2^32 := vy ▸ (show s.word32 (src+4) < 2^32 from Nat.mod_lt _ (by decide))
  simp [S.get] at idx ptr srcEq hi lim
  have addr : (a+8+(M-8))%M = a%M := by unfold M at *;omega
  simp only [S.word32,S.read] at vx vy
  simp [test_pc,firstEdge,S.word32,S.read,applyOp,withPC,S.get,S.base,S.put,S.ptr,S.write,
    Bank.retrieve,cond,cmp,idx,ptr,srcEq,live,addr,Nat.not_le.mpr hi,
    Nat.mod_eq_of_lt (show i < M by omega),Nat.mod_eq_of_lt (show i+1 < M by omega),
    Nat.mod_eq_of_lt srcCap,vx,vy,Nat.mod_eq_of_lt (show x < M by unfold M;omega),
    Nat.mod_eq_of_lt (show y < M by unfold M;omega),pack _ _ hx hy]
  refine ⟨rfl,rfl,rfl,?_⟩
  intro j hj
  simp [S.get,Bank.retrieve,show 11 ≠ j by omega,show 12 ≠ j by omega,
    show 13 ≠ j by omega,show 14 ≠ j by omega,show 15 ≠ j by omega]

theorem second_step (b : EdgeCode) (s : S) (live : s.trap = false)
    (i a src y z : Nat) (idx : s.get 15 = i+1) (ptr : s.get 9 = a+8)
    (base : s.get 12 = src) (hi : i+2 < s.get 20) (lim : s.get 20 < M)
    (vy : s.get 14 = y) (hy : y < 2^32) (vz : s.word32 (src+8) = z) :
    let t := after b.bc secondEdge (.test b.fault 2) s
    Fixed s t ∧ t.pc = b.bc.next ∧ t.ram = (s.write (a+8) (key y z)).ram ∧
    t.get 8 = s.get 8 ∧ t.get 9 = a+8 ∧ t.get 11 = s.get 11 ∧ t.get 12 = src ∧
    t.get 13 = z ∧ t.get 14 = i+2 := by
  have hz : z < 2^32 := vz ▸ (show s.word32 (src+8) < 2^32 from Nat.mod_lt _ (by decide))
  simp [S.get] at idx ptr base vy hi lim
  simp [test_pc,secondEdge,applyOp,withPC,S.get,S.base,S.put,S.ptr,S.write,
    Bank.retrieve,cond,cmp,idx,ptr,base,live,Nat.not_le.mpr hi,
    Nat.mod_eq_of_lt (show i+2 < M by omega),vy,vz,
    Nat.mod_eq_of_lt (show z < M by unfold M;omega),pack _ _ hy hz]
  refine ⟨rfl,rfl,rfl,?_⟩
  intro j hj
  simp [S.get,Bank.retrieve,show 13 ≠ j by omega,show 14 ≠ j by omega]

theorem last_step (b : EdgeCode) (s : S) (live : s.trap = false)
    (i a src z x n : Nat) (idx : s.get 14 = i+2) (ptr : s.get 9 = a+8)
    (base : s.get 12 = src) (hi : i+3 < M) (num : s.get 8 = n+1) (lim : n < M)
    (vz : s.get 13 = z) (hz : z < 2^32) (vx : s.word32 src = x) :
    let t := after b.ca lastEdge (.nonzero b.check.pc 8) s
    Fixed s t ∧ t.pc = (if n = 0 then b.ca.next else b.check.pc) ∧
    t.ram = (s.write (a+16) (key z x)).ram ∧
    t.get 8 = n ∧ t.get 9 = (a+32)%M ∧ t.get 11 = s.get 11 ∧ t.get 12 = i+3 := by
  have hx : x < 2^32 := vx ▸ (show s.word32 src < 2^32 from Nat.mod_lt _ (by decide))
  simp [S.get] at idx ptr base num vz
  have pred : minus (n+1) 1 = n := by unfold minus M at *;omega
  simp [nonzero_pc,lastEdge,applyOp,withPC,S.get,S.base,S.put,S.ptr,S.write,
    Bank.retrieve,idx,ptr,base,live,num,pred,Nat.mod_eq_of_lt lim,Nat.mod_eq_of_lt hi,
    vz,vx,Nat.mod_eq_of_lt (show x < M by unfold M;omega),pack _ _ hz hx]
  refine ⟨rfl,rfl,rfl,?_⟩
  intro j hj
  simp [S.get,Bank.retrieve,show 8 ≠ j by omega,show 9 ≠ j by omega,show 12 ≠ j by omega]

def Apart (src bytes a size : Nat) := src+bytes ≤ a ∨ a+size ≤ src

theorem untouched {s t : S} {a v : Nat} (h : t.ram = (s.write a v).ram)
    (src : Nat) (bound : src < M) (cap : a+8 ≤ M) (align : a%8 = 0)
    (sep : Apart src 4 a 8) : t.word32 src = s.word32 src := by
  unfold Apart at sep
  have ne : a ≠ src/8*8 := by omega
  simp [S.word32,S.read,h,S.write,Bank.retrieve,Nat.mod_eq_of_lt (show src/8*8 < M by omega),
    Nat.mod_eq_of_lt (show a < M by omega),ne]

theorem iterate (p : Program) (b : EdgeCode) (v : b.Valid p) (s : S)
    (pc : s.pc = b.check.pc) (live : s.trap = false) (i a src n : Nat)
    (idx : s.get 12 = i) (ptr : s.get 9 = a+8) (num : s.get 8 = n+1)
    (nCap : n < M) (srcEq : s.get 10+i*4 = src) (srcCap : src+12 ≤ M) (cap : a+24 < M)
    (hi : i+2 < s.get 20) (lim : s.get 20 < M) (align : a%8 = 0)
    (sep : Apart src 12 a 24) :
    let x := s.word32 src
    let y := s.word32 (src+4)
    let z := s.word32 (src+8)
    ∃ t, Runs p s t ∧ Fixed s t ∧ t.pc = (if n = 0 then b.ca.next else b.check.pc) ∧
      t.ram = (triple s a (key x y) (key y z) (key z x)).ram ∧
      t.get 8 = n ∧ t.get 9 = (a+32)%M ∧ t.get 11 = i ∧ t.get 12 = i+3 := by
  have h := bound_step b s live (by omega)
  have r := hop v.check pc live
  generalize after _ _ _ _ = u at h r
  obtain ⟨pu,lu,sp,log,mem,regs⟩ := h
  have eq : ∀ j, u.get j = s.get j := by intro j;simp [S.get,regs]
  have read : ∀ j, u.word32 j = s.word32 j := by intro j;simp [S.word32,S.read,mem]
  have ku : Fixed s u := ⟨lu,sp,log,fun j _ => eq j⟩
  have ha := first_step b u lu i a src (s.word32 src) (s.word32 (src+4))
    (by rw [eq,idx]) (by rw [eq,ptr]) (by rw [eq,srcEq]) (by omega)
    (by rw [eq];omega) (by rw [eq];omega) (read _) (read _)
  have ra := r.thenRun (hop v.ab (pu.trans v.link₁) lu)
  generalize after _ _ _ _ = w at ha ra
  obtain ⟨ka,pa,ma,na,aa,ia,sa,ya,ja⟩ := ha
  have kw := ku.comp ka
  unfold Apart at sep
  have clean : ∀ j, src ≤ j → j+4 ≤ src+12 → w.word32 j = s.word32 j := by
    intro j l g
    exact (untouched ma j (by omega) (by omega) align (by unfold Apart;omega)).trans (read _)
  have hb := second_step b w ka.live i a src (s.word32 (src+4)) (s.word32 (src+8))
    ja aa sa (by rw [kw.regs 20 (by decide)];omega) (by rw [kw.regs 20 (by decide)];omega)
    ya (Nat.mod_lt _ (by decide)) (clean _ (by omega) (by omega))
  have rb := ra.thenRun (hop v.bc (pa.trans v.link₂) ka.live)
  generalize after _ _ _ _ = y at hb rb
  obtain ⟨kb,pb,mb,nb,ab,ib,sb,zb,jb⟩ := hb
  have clean' := untouched mb src (by omega) (by omega) (by omega) (by unfold Apart;omega)
  have hc := last_step b y kb.live i a src (s.word32 (src+8)) (s.word32 src) n
    jb ab sb (by omega) (by rw [nb,na,eq,num]) nCap
    zb (Nat.mod_lt _ (by decide)) (clean'.trans (clean _ (by omega) (by omega)))
  have rc := rb.thenRun (hop v.ca (pb.trans v.link₃) kb.live)
  generalize after _ _ _ _ = z at hc rc
  obtain ⟨kc,pc',mc,nc,ac,ic,jc⟩ := hc
  refine ⟨z,rc,(kw.comp kb).comp kc,pc',?_,nc,ac,ic.trans (ib.trans ia),jc⟩
  simp only [triple,S.write] at ma mb mc ⊢
  rw [mc,mb,ma,mem]

end A64.ISA.Mesh
