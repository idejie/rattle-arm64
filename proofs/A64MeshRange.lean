import A64MeshEntry

namespace A64.ISA.Mesh
open Closure

def Runs (p : Program) (s t : S) := ∃ n, steps p n s = some t

theorem Runs.thenRun {p : Program} {s t u : S} (h : Runs p s t) (k : Runs p t u) :
    Runs p s u := by
  obtain ⟨n,r⟩ := h
  obtain ⟨m,q⟩ := k
  exact ⟨n+m,by rw [steps_add,r]; exact q⟩

def after (b : Piece) (ops : List Op) (last : Op) (s : S) :=
  applyOp (withPC (ops.foldl applyOp s) b.endPC) last

theorem test_pc (b : Piece) (ops : List Op) (s : S) (pc cc : Nat) :
    after b ops (.test pc cc) s =
      withPC (ops.foldl applyOp s) (if cond (ops.foldl applyOp s).flags cc then pc else b.next) := by
  simp [after,applyOp,withPC,Piece.next];split <;> rfl

theorem zero_pc (b : Piece) (ops : List Op) (s : S) (pc a : Nat) :
    after b ops (.zero pc a) s =
      withPC (ops.foldl applyOp s) (if (ops.foldl applyOp s).get a = 0 then pc else b.next) := by
  simp [after,applyOp,withPC,Piece.next,S.get];split <;> rfl

theorem hop {p : Program} {b : Piece} {ops : List Op} {last : Op} {s : S}
    (v : b.Valid p ops [last]) (pc : s.pc = b.pc) (live : s.trap = false) :
    Runs p s (after b ops last s) :=
  ⟨_, Piece.exec v pc live⟩

def rangeHead : List Op :=
  [.sub 10 12 1 true true,.select 10 31 10 3 false,.sub 31 12 0 true true,
   .select 11 31 8 0 false]
def checkOps (off : Nat) : List Op := [.load32 12 9 off,.cmp32 12 2]
def thirdOps : List Op :=
  [.load32 13 9 8,.plus 9 9 11 0,.logic 12 31 10 1,.cmp32 13 2]

structure RangeCode where
  head : Piece
  first : Piece
  second : Piece
  third : Piece
  good : Nat
  bad : Nat

structure RangeCode.Valid (b : RangeCode) (p : Program) : Prop where
  start : b.head.Valid p rangeHead [.zero b.good 12]
  a : b.first.Valid p (checkOps 0) [.test b.bad 2]
  bcheck : b.second.Valid p (checkOps 4) [.test b.bad 2]
  c : b.third.Valid p thirdOps [.test b.head.pc 3]
  one : b.head.next = b.first.pc
  two : b.first.next = b.second.pc
  three : b.second.next = b.third.pc
  fail : b.third.next = b.bad
  distinct : b.good ≠ b.bad

/-- The scan only changes scratch registers, flags and the instruction pointer. -/
structure Keeps (s t : S) : Prop where
  live : t.trap = false
  sp : t.sp = s.sp
  ram : t.ram = s.ram
  calls : t.calls = s.calls
  regs : ∀ i, i < 9 ∨ 13 < i → t.get i = s.get i

theorem Keeps.comp {s t u : S} (h : Keeps s t) (g : Keeps t u) : Keeps s u :=
  ⟨g.live,g.sp.trans h.sp,g.ram.trans h.ram,g.calls.trans h.calls,
    fun i hi => (g.regs i hi).trans (h.regs i hi)⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem head_step (b : RangeCode) (s : S) (live : s.trap = false)
    (stride : s.get 8 = 12) (cap : s.get 12 < M) :
    let t := after b.head rangeHead (.zero b.good 12) s
    Keeps s t ∧ t.pc = (if s.get 12 = 0 then b.good else b.head.next) ∧
    t.get 9 = s.get 9 ∧ t.get 10 = s.get 12 - 1 ∧
    (s.get 12 ≠ 0 → t.get 11 = 12) := by
  simp [S.get] at stride cap
  cases z : s.x.get 12 with
  | zero =>
    simp [zero_pc,rangeHead,applyOp,withPC,cond,cmp,S.base,S.get,S.put,
      Bank.retrieve,stride,live,z,minus,M]
    refine ⟨rfl,rfl,rfl,rfl,?_⟩
    intro i hi; simp [S.get,Bank.retrieve,show 10 ≠ i by omega,show 11 ≠ i by omega]
  | succ n =>
    have pred : minus (n+1) 1 = n := by
      unfold minus; unfold M at *; omega
    have hn : n < M := by omega
    simp [zero_pc,rangeHead,applyOp,withPC,cond,cmp,S.base,S.get,S.put,
      Bank.retrieve,stride,live,z,pred,Nat.mod_eq_of_lt hn,show 12%M = 12 by decide]
    refine ⟨rfl,rfl,rfl,rfl,?_⟩
    intro i hi; simp [S.get,Bank.retrieve,show 10 ≠ i by omega,show 11 ≠ i by omega]

theorem check_step (b : Piece) (bad off : Nat) (s : S) (live : s.trap = false) :
    let t := after b (checkOps off) (.test bad 2) s
    Keeps s t ∧ t.pc = (if read32 s (s.get 9+off) < s.get 2%2^32 then b.next else bad) ∧
    t.get 9 = s.get 9 ∧ t.get 10 = s.get 10 ∧ t.get 11 = s.get 11 := by
  have small : s.word32 (s.get 9+off) < M :=
    Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < 2^32)) (by decide)
  have half : s.word32 (s.get 9+off) < 2^32 := Nat.mod_lt _ (by decide)
  simp [S.get] at small half
  simp [test_pc,checkOps,applyOp,withPC,Piece.next,cond,cmp32,S.base,S.get,S.put,
    Bank.retrieve,live,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt half,Keeps,
    show read32 = S.word32 from rfl]
  refine ⟨⟨rfl,rfl,rfl,rfl,?_⟩,?_⟩
  · intro i hi; simp [S.get,Bank.retrieve,show 12 ≠ i by omega]
  · split <;> split <;> first | rfl | omega

theorem third_step (b : RangeCode) (s : S) (live : s.trap = false)
    (stride : s.get 11 = 12) (cap : s.get 10 < M) :
    let t := after b.third thirdOps (.test b.head.pc 3) s
    Keeps s t ∧ t.pc = (if read32 s (s.get 9+8) < s.get 2%2^32 then b.head.pc else b.third.next) ∧
    t.get 9 = (s.get 9+12)%M ∧ t.get 12 = s.get 10 := by
  have small : s.word32 (s.get 9+8) < M :=
    Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < 2^32)) (by decide)
  have half : s.word32 (s.get 9+8) < 2^32 := Nat.mod_lt _ (by decide)
  simp [S.get] at small half stride cap
  simp [test_pc,thirdOps,applyOp,withPC,cond,cmp32,S.base,S.get,S.put,
    Bank.retrieve,live,stride,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt half,
    Nat.mod_eq_of_lt cap,show read32 = S.word32 from rfl]
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro i hi
  simp [S.get,Bank.retrieve,show 13 ≠ i by omega,show 9 ≠ i by omega,show 12 ≠ i by omega]

theorem Keeps.load {s t : S} (h : Keeps s t) (a : Nat) : read32 t a = read32 s a := by
  simp [read32,S.read,h.ram]

def Rows (s : S) (a : Nat) : List Triangle → Prop
  | [] => True
  | x::xs => row s a = x ∧ Rows s ((a+12)%M) xs

theorem Keeps.rows {s t : S} (h : Keeps s t) (a : Nat) (xs : List Triangle) :
    Rows s a xs → Rows t a xs := by
  induction xs generalizing a with
  | nil => exact fun _ => trivial
  | cons x xs ih =>
    simp only [Rows,row,h.load]
    exact fun z => ⟨z.1,ih _ z.2⟩

theorem Slice.rows {s : S} {a : Nat} {xs : List Triangle} (h : Slice s a xs) : Rows s a xs := by
  induction xs generalizing a with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨h.cells ⟨0,by simp⟩,?_⟩
    cases xs with
    | nil => trivial
    | cons y ys =>
      have cap := h.bound
      simp only [List.length_cons] at cap
      rw [Nat.mod_eq_of_lt (show a+12 < M by omega)]
      apply ih
      refine ⟨by have := h.aligned;omega,by simp only [List.length_cons];omega,?_⟩
      intro i
      have cell := h.cells ⟨i.val+1,by simp⟩
      rw [show a+12+i.val*12 = a+(i.val+1)*12 by omega]
      exact cell

def AllIn (n : Nat) (xs : List Triangle) := ∀ x ∈ xs, inRange n x

theorem scan (p : Program) (b : RangeCode) (v : b.Valid p)
    (xs : List Triangle) (n : Nat) (s : S) (pc : s.pc = b.head.pc)
    (live : s.trap = false) (stride : s.get 8 = 12) (count : s.get 12 = xs.length)
    (cap : xs.length < M) (verts : s.get 2%2^32 = n) (data : Rows s (s.get 9) xs) :
    ∃ t, Runs p s t ∧ Keeps s t ∧
      ((t.pc = b.good ∧ AllIn n xs) ∨ (t.pc = b.bad ∧ ¬ AllIn n xs)) := by
  induction xs generalizing s with
  | nil =>
    have h := head_step b s live stride (by omega)
    refine ⟨_,hop v.start pc live,h.1,Or.inl ⟨?_,by simp [AllIn]⟩⟩
    simp [h.2.1,count]
  | cons x xs ih =>
    have pos : s.get 12 ≠ 0 := by simp [count]
    have hn := head_step b s live stride (by omega)
    have run := hop v.start pc live
    generalize after _ _ _ _ = u at hn run
    obtain ⟨ku,pu,au,du,su⟩ := hn
    rw [if_neg pos,v.one] at pu
    have hu := check_step b.first b.bad 0 u ku.live
    have ru := run.thenRun (hop v.a pu ku.live)
    generalize after _ _ _ _ = w at hu ru
    obtain ⟨kw,pw,aw,dw,sw⟩ := hu
    have kw' := ku.comp kw
    obtain ⟨r,rs⟩ := data
    subst x
    rw [au,Nat.add_zero,ku.load,ku.regs 2 (by decide),verts,v.two] at pw
    by_cases a : read32 s (s.get 9) < n
    · rw [if_pos a] at pw
      have hw := check_step b.second b.bad 4 w kw.live
      have rw' := ru.thenRun (hop v.bcheck pw kw.live)
      generalize after _ _ _ _ = y at hw rw'
      obtain ⟨ky,py,ay,dy,sy⟩ := hw
      have ky' := kw'.comp ky
      rw [aw,au,kw'.load,kw'.regs 2 (by decide),verts,v.three] at py
      by_cases d : read32 s (s.get 9+4) < n
      · rw [if_pos d] at py
        have hy := third_step b y ky.live (by rw [sy,sw,su pos]) (by rw [dy,dw,du];omega)
        have ry := rw'.thenRun (hop v.c py ky.live)
        generalize after _ _ _ _ = z at hy ry
        obtain ⟨kz,pz,az,dz⟩ := hy
        have kz' := ky'.comp kz
        rw [ay,aw,au,ky'.load,ky'.regs 2 (by decide),verts,v.fail] at pz
        by_cases c : read32 s (s.get 9+8) < n
        · rw [if_pos c] at pz
          obtain ⟨t,rt,kt,exit⟩ := ih z pz kz.live (by rw [kz'.regs 8 (by decide),stride])
            (by rw [dz,dy,dw,du,count];simp) (by simp at cap;omega)
            (by rw [kz'.regs 2 (by decide),verts]) (by rw [az,ay,aw,au];exact kz'.rows _ _ rs)
          refine ⟨t,ry.thenRun rt,kz'.comp kt,?_⟩
          simpa [AllIn,inRange,row,a,d,c] using exit
        · exact ⟨z,ry,kz',Or.inr ⟨by rw [pz,if_neg c],fun h => c (h (row s (s.get 9)) (by simp)).2.2⟩⟩
      · exact ⟨y,rw',ky',Or.inr ⟨by rw [py,if_neg d],fun h => d (h (row s (s.get 9)) (by simp)).2.1⟩⟩
    · exact ⟨w,ru,kw',Or.inr ⟨by rw [pw,if_neg a],fun h => a (h (row s (s.get 9)) (by simp)).1⟩⟩

theorem entry_scan (p : Program) (c : Code) (v : c.Valid p)
    (b : RangeCode) (ok : b.Valid p) (link : c.setup.endPC = b.head.pc)
    (s : S) (pc : s.pc = c.save.pc) (live : s.trap = false)
    (stack : Stack s) (xs : List Triangle) (n : Fin (2^32)) (h : Arguments s xs n) :
    ∃ t, Runs p s t ∧ Frame s t ∧ t.trap = false ∧ t.calls = s.calls ∧
      t.get 0 = s.get 0 ∧ t.get 1 = xs.length ∧ Slice t (t.get 0) xs ∧
      ((t.pc = b.good ∧ AllIn n.val xs) ∨ (t.pc = b.bad ∧ ¬ AllIn n.val xs)) := by
  obtain ⟨u,run,r,count,verts,slice,cap,_⟩ := entry p c v s pc live stack xs n h
  obtain ⟨t,path,k,out⟩ := scan p b ok xs n.val u (r.pc.trans link) r.live r.stride count
    (by unfold M;omega) verts slice.rows
  have base := (k.regs 0 (by decide)).trans (r.keep 0 (by decide) (by decide) (by decide))
  refine ⟨t,Runs.thenRun ⟨_,run⟩ path,?_,k.live,k.calls.trans r.calls,base,
    (k.regs 1 (by decide)).trans ((r.keep 1 (by decide) (by decide) (by decide)).trans h.count),?_,out⟩
  · have f := r.frame
    constructor
    · exact k.sp.trans f.sp
    · rw [k.sp];exact f.aligned
    · simpa only [S.read,k.ram,k.sp] using (show
        [0,8,16,24,32,40].map (fun i => u.read (u.sp+i)) =
          [22,21,20,19,29,30].map s.get from f.slots)
    · intro a ha ha'
      simpa only [S.read,k.ram] using f.outside a ha ha'
  · rw [base,← r.ptr]
    exact ⟨slice.aligned,slice.bound,fun i => by
      simpa only [row,read32,S.read,k.ram] using slice.cells i⟩

end A64.ISA.Mesh
