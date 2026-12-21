import A64MaskPass
namespace A64.ISA.Mask
open A64.Data Radix

structure Code where
  wide : Piece
  fold : Piece
  setup : Piece
  tail : Piece

def Code.Valid (p : Program) (r : Code) :=
  r.wide.Valid p neon [.test r.wide.pc 1] ∧ r.wide.next = r.fold.pc ∧
  r.fold.Valid p foldOps [.test r.tail.next 0] ∧ r.fold.next = r.setup.pc ∧
  r.setup.Valid p tailOps [] ∧ r.setup.endPC = r.tail.pc ∧
  r.tail.Valid p single [.test r.tail.pc 1]

def Finish (r : Code) (s : S) :=
  applyOp (withPC (horStep s) r.fold.endPC) (.test r.tail.next 0)

theorem ext_core (s : S) (a b c : Nat) : core (applyOp s (.extract a b c)) = core s := rfl

theorem mov_core (s : S) (d a : Nat) (h : d ≠ 31) :
    core (applyOp s (.fmov d a)) =
      {core s with x := (core s).x.insert d ((s.vec a).1%M)} := by
  simp [applyOp,S.put,h,core]

theorem cmp_core (s : S) :
    core (applyOp s (.sub 31 22 8 false true)) =
      {core s with flags := cmp ((core s).x.get 22) ((core s).x.get 8)} := rfl

theorem hor_regs (s : S) :
    (horStep s).flags = cmp (s.get 22) (s.get 8) ∧ (horStep s).get 8 = s.get 8 ∧
    (horStep s).trap = s.trap ∧ Frame s (horStep s) := by
  have h : ∃ x y, core (horStep s) =
      {core s with x := (s.x.insert 21 x).insert 23 y, flags := cmp (s.x.get 22) (s.x.get 8)} := by
    simp only [horStep,foldOps,List.foldl_cons,List.foldl_nil,cmp_core,logic_core,ext_core,
      mov_core _ 21 _ (by decide),mov_core _ 23 _ (by decide),Bank.retrieve]
    simp only [core,Bank.retrieve,show (23:Nat) ≠ 22 by decide,show (21:Nat) ≠ 22 by decide,
      show (23:Nat) ≠ 8 by decide,show (21:Nat) ≠ 8 by decide,if_false]
    exact ⟨_,_,rfl⟩
  obtain ⟨a,b,h⟩ := h
  generalize horStep s = t at *
  simp only [core,Core.mk.injEq] at h
  obtain ⟨x,f,m,sp,c,tr⟩ := h
  simp [Frame,S.get,x,f,m,sp,c,tr,Bank.retrieve]
  intro i a b c d e
  simp [Ne.symm d,Ne.symm e]

theorem finish (r : Code) (s : S) :
    (Finish r s).pc = (if s.get 22 = s.get 8 then r.tail.next else r.fold.next) ∧
    (Finish r s).trap = s.trap ∧ Frame s (Finish r s) ∧ (Finish r s).get 8 = s.get 8 ∧
    acc (Finish r s) = reduce (lanes s) := by
  obtain ⟨flag,keep,trap,frame⟩ := hor_regs s
  have val := horizontal_eq s
  unfold Finish
  generalize horStep s = v at flag keep trap frame val
  by_cases eq : s.get 22 = s.get 8 <;>
    simp only [applyOp,withPC,cond,flag,cmp,eq,Piece.next] <;> simp [eq] <;>
    exact ⟨trap,frame,keep,val⟩

theorem prepare (p : Program) (r : Code) (v : r.Valid p) (s : S)
    (pc : s.pc = r.setup.pc) (live : s.trap = false) (n : Nat) (xs : List Nat)
    (len : s.get 22 = n+xs.length) (off : s.get 8 = n) (more : xs ≠ [])
    (view : Span s (s.get 19+n*8) xs) :
    ∃ t, steps p (r.setup.body.length+xs.length*(r.tail.body.length+1)) s = some t ∧
      t.pc = r.tail.next ∧ t.trap = false ∧ Frame s t ∧ acc t = merge (acc s) (measure xs) := by
  obtain ⟨_,_,_,_,init,link,loop⟩ := v
  let u := withPC (tailOps.foldl applyOp s) r.setup.endPC
  have path : steps p r.setup.body.length s = some u := Piece.exec init pc live
  have cap := view.cap
  have ptr : u.get 8 = s.get 19+n*8 := by
    simp [S.get] at off cap
    simp [u,withPC,tailOps,applyOp,S.get,S.put,Bank.retrieve,off,Nat.mod_eq_of_lt (by omega : s.x.get 19+n*8 < M)]
  have count : u.get 9 = xs.length := by
    simp [S.get] at len off
    simp [u,withPC,tailOps,applyOp,S.get,S.put,Bank.retrieve,off,len,minus,M]
    unfold M at cap; omega
  have frame : Frame s u := by
    refine ⟨rfl,rfl,rfl,?_⟩
    intro i a b c d e
    simp [u,withPC,tailOps,applyOp,S.get,S.put,Bank.retrieve,Ne.symm a,Ne.symm b]
  have same : acc u = acc s := by simp [acc,u,withPC,tailOps,applyOp,S.get,S.put,Bank.retrieve]
  obtain ⟨t,h,exit,ok,f,res⟩ := scalar p r.tail loop xs _ u
    ⟨view.cap,view.keys⟩ live (by simp [u,withPC,link,more]) ptr count
  exact ⟨t,by rw [steps_add,path];exact h,exit,ok,frame.trans f,by rw [res,same]⟩

theorem measure_append (xs ys : List Nat) :
    measure (xs++ys) = merge (measure xs) (measure ys) := by
  induction xs with
  | nil => simp only [List.nil_append]; rw [merge_comm,merge_empty]
  | cons x xs ih => rw [List.cons_append,cons_measure,ih,cons_measure,merge_assoc]

def Code.cost (r : Code) (k rem : Nat) :=
  k*(r.wide.body.length+1)+(r.fold.body.length+1)+
    (if rem = 0 then 0 else r.setup.body.length+rem*(r.tail.body.length+1))

theorem test_steps {p : Program} {r : Piece} {ops : List Op} {target : Nat}
    (v : r.Valid p ops [.test target 0]) {s : S} (pc : s.pc = r.pc) (live : s.trap = false) :
    steps p (r.body.length+1) s =
      some (applyOp (withPC (ops.foldl applyOp s) r.endPC) (.test target 0)) :=
  Piece.exec v pc live

theorem bridge_steps {p : Program} {r : Code} (v : r.Valid p) {s : S}
    (pc : s.pc = r.wide.next) (live : s.trap = false) :
    steps p (r.fold.body.length+1) s = some (Finish r s) :=
  test_steps v.2.2.1 (pc.trans v.2.1) live

set_option maxHeartbeats 700000 in
theorem result (p : Program) (r : Code) (v : r.Valid p) (s : S) (xs ys : List Nat)
    (k : Nat) (size : xs.length = k*8) (view : Span s (s.get 19) (xs++ys))
    (live : s.trap = false) (pc : s.pc = if k = 0 then r.fold.pc else r.wide.pc)
    (init : reduce (lanes s) = measure []) (ptr : s.get 9 = (s.get 19+32)%M)
    (len : s.get 10 = xs.length) (n : s.get 22 = xs.length+ys.length)
    (off : s.get 8 = xs.length) :
    ∃ t, steps p (r.cost k ys.length) s = some t ∧ t.pc = r.tail.next ∧
      t.trap = false ∧ Frame s t ∧ acc t = measure (xs++ys) := by
  have cap := view.cap
  rw [List.length_append] at cap
  have front : Span s (s.get 19) xs := by
    refine ⟨by omega,?_⟩
    intro i hi
    simpa [source,List.getElem?_append_left hi] using view.keys i (by simp; omega)
  obtain ⟨u,h,exit,ok,f,keep,val⟩ := bulk p r.wide v.1 k xs _ s front size live
    (by rw [v.2.1]; exact pc) ptr len
  have bridge := bridge_steps v exit ok
  have join := steps_add p (k*(r.wide.body.length+1)) (r.fold.body.length+1) s
  rw [h,Option.some_bind,bridge] at join
  obtain ⟨loc,alive,g,saved,out⟩ := finish r u
  generalize Finish r u = w at loc alive g saved out join
  have eq8 := keep.trans off
  have eq22 := (f.2.2.2 22 (by decide) (by decide) (by decide) (by decide) (by decide)).trans n
  rw [eq22,eq8,v.2.2.2.1] at loc
  rw [val,init,merge_comm,merge_empty] at out
  have fg := f.trans g
  by_cases empty : ys = []
  · subst ys
    exact ⟨_,by simpa [Code.cost] using join,by simpa using loc,alive.trans ok,fg,by simpa using out⟩
  have rem : ys.length ≠ 0 := fun e => empty (List.eq_nil_of_length_eq_zero e)
  have rest := view.drop fg.1 xs.length (by simp)
  rw [List.drop_left] at rest
  have base := fg.2.2.2 19 (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨t,last,back,good,j,res⟩ := prepare p r v _ (loc.trans (if_neg (by omega))) (alive.trans ok)
    xs.length ys ((g.2.2.2 22 (by decide) (by decide) (by decide) (by decide) (by decide)).trans eq22)
    (saved.trans eq8) empty (by rw [base];exact rest)
  exact ⟨t,by rw [Code.cost,if_neg (by omega),steps_add,join];exact last,
    back,good,fg.trans j,by rw [res,out,measure_append]⟩
end A64.ISA.Mask
