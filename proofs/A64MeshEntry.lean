import A64Slice
namespace A64.ISA.Mesh
open Closure

def nullOps : List Op :=
  [.sub 31 0 0 true true,.ccmpImm 1 0 0 4,.select 8 31 31 0 true]
def limitOps : List Op :=
  [.literal 9 0x5555555555555555,.top16 9 0x555,.sub 31 1 9 false true]
def guardOps := nullOps ++ limitOps

def args : List Op := [.literal 8 12,.logic 12 31 1 1,.logic 9 31 0 1]

structure Code where
  save : Piece
  size : Piece
  null : Piece
  setup : Piece
  fault : Piece

def Code.Valid (p : Program) (b : Code) :=
  Saves p b.save ∧ b.save.endPC = b.size.pc ∧
  b.size.Valid p guardOps [.test b.fault.pc 8] ∧ b.size.next = b.null.pc ∧
  b.null.Valid p [] [.bitSet b.fault.pc 8 0] ∧ b.null.next = b.setup.pc ∧
  b.setup.Valid p args [] ∧ BreakAt p b.fault

def invalid (s : S) := limit < s.get 1 ∨ (s.get 0 = 0 ∧ s.get 1 ≠ 0)

def Code.cost (b : Code) (s : S) :=
  b.save.body.length + (b.size.body.length+1) +
    if limit < s.get 1 then b.fault.body.length+1
    else b.null.body.length+1 +
      if s.get 0 = 0 ∧ s.get 1 ≠ 0 then b.fault.body.length+1 else b.setup.body.length

def Preserved (s t : S) := t.sp = s.sp ∧ t.ram = s.ram ∧ t.trap = s.trap ∧
  t.calls = s.calls ∧ ∀ j, j ≠ 8 → j ≠ 9 → t.get j = s.get j

theorem null_state (s : S) :
    let u := nullOps.foldl applyOp s
    Preserved s u ∧ (u.get 8).testBit 0 = decide (s.get 0 = 0 ∧ s.get 1 ≠ 0) := by
  simp [Preserved,nullOps,applyOp,S.put,S.base,S.get,Bank.retrieve]
  constructor
  · intro j a b; simp [Ne.symm a]
  · by_cases a : s.x.get 0 = 0 <;> by_cases b : s.x.get 1 = 0 <;>
      simp [cond,cmp,flagsOf,a,b,M,show Nat.testBit 4 2 = true by decide]

theorem limit_state (s : S) :
    let u := limitOps.foldl applyOp s
    Preserved s u ∧ cond u.flags 8 = decide (limit < s.get 1) ∧ u.get 8 = s.get 8 := by
  simp [Preserved,limitOps,applyOp,S.put,S.base,S.get,Bank.retrieve,cond,cmp,limit,M]
  constructor
  · intro j a b;simp [Ne.symm b]
  · apply Bool.eq_iff_iff.mpr;simp;omega

theorem guard_state (s : S) :
    let u := guardOps.foldl applyOp s
    Preserved s u ∧ cond u.flags 8 = decide (limit < s.get 1) ∧
    (u.get 8).testBit 0 = decide (s.get 0 = 0 ∧ s.get 1 ≠ 0) := by
  rw [guardOps,List.foldl_append]
  have q := null_state s
  generalize nullOps.foldl applyOp s = t at q ⊢
  obtain ⟨a,b,c,d,f⟩ := q.1
  obtain ⟨⟨i,j,k,l,g⟩,flag,val⟩ := limit_state t
  exact ⟨⟨i.trans a,j.trans b,k.trans c,l.trans d,fun r x y => (g r x y).trans (f r x y)⟩,
    by rw [flag,f 1 (by decide) (by decide)],by rw [val];exact q.2⟩

theorem guard_run (p : Program) (b : Code) (v : b.Valid p) (s : S)
    (pc : s.pc = b.save.pc) (live : s.trap = false) :
    ∃ t, steps p (b.save.body.length+(b.size.body.length+1)) s = some t ∧
      t.pc = (if limit < s.get 1 then b.fault.pc else b.null.pc) ∧
      Preserved (push s) t ∧ (t.get 8).testBit 0 = decide (s.get 0 = 0 ∧ s.get 1 ≠ 0) := by
  obtain ⟨save,next,size,fall,_⟩ := v
  have start := save_run save s pc live
  let a := withPC (push s) b.save.endPC
  have path := Piece.exec size (s := a) next live
  have eq : a.get = s.get := rfl
  have state := guard_state a
  dsimp only at state
  rw [eq] at state
  generalize guardOps.foldl applyOp a = u at path state
  obtain ⟨h,flag,bit⟩ := state
  refine ⟨_,by rw [steps_add,start,Option.some_bind];exact path,?_⟩
  simp only [List.foldl_cons,List.foldl_nil,applyOp,withPC,flag,decide_eq_true_eq,← fall,Piece.next]
  split <;> exact ⟨rfl,⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩,bit⟩

structure Ready (b : Code) (s t : S) : Prop where
  pc : t.pc = b.setup.endPC
  live : t.trap = false
  frame : Frame s t
  calls : t.calls = s.calls
  stride : t.get 8 = 12
  ptr : t.get 9 = s.get 0
  count : t.get 12 = s.get 1
  keep : ∀ i, i ≠ 8 → i ≠ 9 → i ≠ 12 → t.get i = s.get i

theorem frame_eq {s t : S} (stack : Stack s) (sp : t.sp = (push s).sp)
    (ram : t.ram = (push s).ram) : Frame s t := by
  have f := saved s stack
  have read : t.read = (push s).read := by funext a;rw [S.read,S.read,ram]
  exact ⟨sp.trans f.sp,by rw [sp];exact f.aligned,by rw [sp,read];exact f.slots,
    by rw [read];exact f.outside⟩

theorem enter (p : Program) (b : Code) (v : b.Valid p) (s : S)
    (pc : s.pc = b.save.pc) (live : s.trap = false) (stack : Stack s)
    (src : s.get 0 < M) (len : s.get 1 ≤ limit) (nonnull : s.get 0 = 0 → s.get 1 = 0) :
    ∃ t, steps p (b.cost s) s = some t ∧ Ready b s t := by
  obtain ⟨u,path,loc,h,bit⟩ := guard_run p b v s pc live
  obtain ⟨_,_,_,_,null,next,setup,_⟩ := v
  have short : ¬limit < s.get 1 := by omega
  have good : ¬(s.get 0 = 0 ∧ s.get 1 ≠ 0) := fun a => a.2 (nonnull a.1)
  rw [if_neg short] at loc
  rw [decide_eq_false good] at bit
  have ok : u.trap = false := h.2.2.1.trans live
  have check : steps p (b.null.body.length+1) u = some (withPC u b.null.next) := by
    have x := Piece.exec null loc ok
    simp [S.get] at bit
    simpa [applyOp,withPC,S.get,bit,Piece.next] using x
  have last := Piece.exec setup (s := withPC u b.null.next) next ok
  simp [args,applyOp,withPC,S.put,S.get,Bank.retrieve] at last
  rw [Code.cost,if_neg short,if_neg good,steps_add,path,Option.some_bind,steps_add,check,Option.some_bind]
  have regs (j : Nat) (a : j ≠ 8) (c : j ≠ 9) : u.get j = s.get j :=
    h.2.2.2.2 j a c
  have ptr := regs 0 (by decide) (by decide)
  have n := regs 1 (by decide) (by decide)
  have small : s.get 1 < M := Nat.lt_of_le_of_lt len (by decide)
  simp [S.get] at ptr n src small
  refine ⟨_,last,rfl,ok,frame_eq stack h.1 h.2.1,h.2.2.2.1,?_,?_,?_,?_⟩
  · simp [args,applyOp,withPC,S.put,S.get,Bank.retrieve,M]
  · simp [args,applyOp,withPC,S.put,S.get,Bank.retrieve,ptr,Nat.mod_eq_of_lt src]
  · simp [args,applyOp,withPC,S.put,S.get,Bank.retrieve,n,Nat.mod_eq_of_lt small]
  · intro j a c d
    rw [← regs j a c]
    simp [args,applyOp,withPC,S.put,S.get,Bank.retrieve,Ne.symm a,Ne.symm c,Ne.symm d]

/-- Reject invalid arguments before any triangle load. This statement
    does not assume the presence of an input slice. -/
theorem reject (p : Program) (b : Code) (v : b.Valid p) (s : S)
    (pc : s.pc = b.save.pc) (live : s.trap = false) (stack : Stack s) (bad : invalid s) :
    ∃ t, steps p (b.cost s) s = some t ∧ t.trap = true ∧ t.pc = b.fault.endPC ∧
      Frame s t ∧ t.calls = s.calls ∧ step p t = none := by
  obtain ⟨u,path,loc,h,bit⟩ := guard_run p b v s pc live
  obtain ⟨_,_,_,_,null,_,_,trap⟩ := v
  have ok : u.trap = false := h.2.2.1.trans live
  refine ⟨{u with pc := b.fault.endPC,trap := true},?_,rfl,rfl,
    frame_eq stack h.1 h.2.1,h.2.2.2.1,by simp [step]⟩
  rw [Code.cost,steps_add,path,Option.some_bind]
  by_cases large : limit < s.get 1
  · rw [if_pos large] at loc ⊢
    exact break_run trap u loc ok
  have used := bad.resolve_left large
  rw [if_neg large] at loc ⊢
  rw [decide_eq_true used] at bit
  have check : steps p (b.null.body.length+1) u = some (withPC u b.fault.pc) := by
    have x := Piece.exec null loc ok
    simp [S.get] at bit
    simpa [applyOp,withPC,S.get,bit] using x
  rw [if_pos used,steps_add,check,Option.some_bind]
  exact break_run trap _ rfl ok

/-- The original slice is passed as pointer and count. Only the low
    32 bits of x2 carry vertex_count. -/
structure Arguments (s : S) (tris : List Triangle) (vertices : Fin (2^32)) : Prop where
  ptr : s.get 0 < M
  count : s.get 1 = tris.length
  verticesEq : s.get 2 % 2^32 = vertices.val
  slice : Slice s (s.get 0) tris
  nonnull : s.get 0 = 0 → tris.length = 0
  capacity : tris.length ≤ limit
  separate : Disjoint s (s.get 0) tris.length

theorem entry (p : Program) (b : Code) (v : b.Valid p) (s : S)
    (pc : s.pc = b.save.pc) (live : s.trap = false) (stack : Stack s)
    (tris : List Triangle) (vertices : Fin (2^32)) (h : Arguments s tris vertices) :
    ∃ t, steps p (b.cost s) s = some t ∧ Ready b s t ∧
      t.get 12 = tris.length ∧ t.get 2 % 2^32 = vertices.val ∧
      Slice t (t.get 9) tris ∧ tris.length*3*8 < 2^63 ∧
      ∀ (i : Fin tris.length) (j : Fin 3),
        let a := t.get 9+i.val*12+j.val*4
        t.get 9 ≤ a ∧ a+4 ≤ t.get 9+tris.length*12 ∧ a%4 = 0 ∧ a+4 ≤ M := by
  obtain ⟨t,path,r⟩ := enter p b v s pc live stack h.ptr
    (by rw [h.count];exact h.capacity) (by rw [h.count];exact h.nonnull)
  have view := r.frame.slice stack h.slice h.separate
  rw [← r.ptr] at view
  have cap := h.capacity
  unfold limit at cap
  exact ⟨t,path,r,r.count.trans h.count,by rw [r.keep 2 (by decide) (by decide) (by decide),h.verticesEq],
    view,by omega,address view⟩
end A64.ISA.Mesh
