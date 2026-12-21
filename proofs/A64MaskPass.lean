import A64MaskLoop
namespace A64.ISA.Mask
open A64.Data Radix

theorem body_steps {p : Program} {r : Piece} {ops : List Op} {s : S}
    (v : r.Valid p ops [.test r.pc 1]) (pc : s.pc = r.pc) (live : s.trap = false) :
    steps p (r.body.length+1) s = some (latch r (ops.foldl applyOp s)) :=
  Piece.exec v pc live

theorem scalar (p : Program) (r : Piece) (valid : r.Valid p single [.test r.pc 1])
    (xs : List Nat) (a : Nat) (s : S) (view : Span s a xs) (live : s.trap = false)
    (pc : s.pc = if xs = [] then r.next else r.pc)
    (ptr : s.get 8 = a) (len : s.get 9 = xs.length) :
    ∃ t, steps p (xs.length*(r.body.length+1)) s = some t ∧ t.pc = r.next ∧
      t.trap = false ∧ Frame s t ∧ acc t = merge (acc s) (measure xs) := by
  induction xs generalizing a s with
  | nil =>
    exact ⟨s,by simp [steps],by simpa using pc,live,⟨rfl,rfl,rfl,fun _ _ _ _ _ _ => rfl⟩,
      (merge_empty _).symm⟩
  | cons x xs ih =>
    simp only [List.length_cons] at len
    have cap := view.cap
    simp only [List.length_cons] at cap
    obtain ⟨flag,addr,num,frame⟩ := one_regs s
    have path : steps p (r.body.length+1) s = some (latch r (oneStep s)) :=
      body_steps valid (s := s) (by simpa using pc) live
    have value := scalar_eq s
    have trap : (oneStep s).trap = false := by simpa [oneStep,single,applyOp,S.put,S.ptr] using live
    generalize oneStep s = v at path flag addr num frame value trap
    let u := latch r v
    have eq : u = _ := latch_eq r _ _ _ flag
    have f : Frame s u := by rw [eq]; exact frame
    have alive : u.trap = false := by rw [eq]; exact trap
    have loc : u.pc = if xs = [] then r.next else r.pc := by simp [eq,len]
    have plus : u.get 8 = a+8 := by rw [eq]; change v.get 8 = _; rw [addr,ptr,Nat.mod_eq_of_lt (by omega)]
    have dec : u.get 9 = xs.length := by
      rw [eq]; change v.get 9 = _
      rw [num,len]; unfold minus M at *; omega
    have key : s.read (s.get 8) = x := by simpa [ptr,cells,source] using view.keys 0 (by simp)
    have val : acc u = merge (one x) (acc s) := by
      rw [eq]; change acc v = _; rw [value,key]
    obtain ⟨t,h,exit,ok,g,res⟩ := ih _ u (view.drop f.1 1 (by simp)) alive loc plus dec
    refine ⟨t,?_,exit,ok,f.trans g,?_⟩
    · rw [List.length_cons,Nat.succ_mul,Nat.add_comm,steps_add,path]; exact h
    · rw [res,val,merge_comm (one x),merge_assoc,cons_measure]

theorem eight (s : S) (a : Nat) (xs : List Nat) (h : 8 ≤ xs.length)
    (view : Span s a xs) (ptr : s.get 9 = a+32) :
    merge (reduce (lanes (vecStep s))) (measure (xs.drop 8)) =
      merge (reduce (lanes s)) (measure xs) := by
  rw [vector_eq _ _ ptr (by have := view.cap; omega),group_reduce]
  have key := view.keys
  rw [key 0 (by omega),key 1 (by omega),key 2 (by omega),key 3 (by omega),
      key 4 (by omega),key 5 (by omega),key 6 (by omega),key 7 (by omega)]
  clear key view
  iterate 8
    cases xs <;> simp only [List.length_nil,List.length_cons] at h <;> try omega
    rename_i x xs
  simp [source,cons_measure,merge_assoc]

theorem bulk (p : Program) (r : Piece) (valid : r.Valid p neon [.test r.pc 1])
    (k : Nat) (xs : List Nat) (a : Nat) (s : S) (view : Span s a xs)
    (size : xs.length = k*8) (live : s.trap = false)
    (pc : s.pc = if k = 0 then r.next else r.pc)
    (ptr : s.get 9 = (a+32)%M) (len : s.get 10 = xs.length) :
    ∃ t, steps p (k*(r.body.length+1)) s = some t ∧ t.pc = r.next ∧
      t.trap = false ∧ Frame s t ∧ t.get 8 = s.get 8 ∧
      reduce (lanes t) = merge (reduce (lanes s)) (measure xs) := by
  induction k generalizing a s xs with
  | zero =>
    have nil := List.eq_nil_of_length_eq_zero size
    exact ⟨s,by simp [steps],by simpa using pc,live,⟨rfl,rfl,rfl,fun _ _ _ _ _ _ => rfl⟩,
      rfl,by rw [nil,merge_empty]⟩
  | succ k ih =>
    have cap := view.cap
    have fit : 8 ≤ xs.length := by omega
    rw [Nat.mod_eq_of_lt (by omega : a+32 < M)] at ptr
    obtain ⟨flag,addr,num,keep,frame,trap⟩ := vec_regs s
    have path : steps p (r.body.length+1) s = some (latch r (vecStep s)) :=
      body_steps valid (s := s) (by simpa using pc) live
    have value := eight _ _ _ fit view ptr
    generalize vecStep s = v at path flag addr num keep frame trap value
    let u := latch r v
    have eq : u = _ := latch_eq r _ _ _ flag
    have f : Frame s u := by rw [eq]; exact frame
    have alive : u.trap = false := by rw [eq]; exact trap.trans live
    have loc : u.pc = if k = 0 then r.next else r.pc := by rw [eq]; dsimp; split <;> split <;> first | rfl | omega
    have plus : u.get 9 = (a+8*8+32)%M := by
      rw [eq]; change v.get 9 = _; rw [addr,ptr]
    have dec : u.get 10 = (xs.drop 8).length := by
      rw [eq]; change v.get 10 = _
      rw [num,len,List.length_drop]; unfold minus M at *; omega
    obtain ⟨t,h,exit,ok,g,same,res⟩ := ih _ _ u (view.drop f.1 8 fit)
      (by rw [List.length_drop]; omega) alive loc plus dec
    refine ⟨t,?_,exit,ok,f.trans g,same.trans (by rw [eq]; exact keep),?_⟩
    · rw [Nat.succ_mul,Nat.add_comm,steps_add,path]; exact h
    · rw [res,eq]; exact value

end A64.ISA.Mask
