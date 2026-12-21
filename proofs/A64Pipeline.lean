import A64Connect
namespace A64.ISA.Pass
open A64.Data Radix Count
variable {l : Count.Layout}

/-- The mask loops have separate initialized entries for short and long inputs. -/
structure MaskEntry (r : Mask.Code) (xs : List Nat) (s : S) : Prop where
  pc : s.pc = if xs.length < 8 then r.setup.pc else r.wide.pc
  off : s.get 8 = xs.length/8*8
  scalar : xs.length < 8 → Mask.acc s = measure []
  vector : 8 ≤ xs.length → reduce (Mask.lanes s) = measure [] ∧
    s.get 9 = (s.get 19+32)%M ∧ s.get 10 = xs.length/8*8

def maskCost (r : Mask.Code) (len : Nat) :=
  if len < 8 then r.setup.body.length+len*(r.tail.body.length+1)
  else r.cost (len/8) (len%8)

theorem reduce_span (p : Program) (r : Mask.Code) (v : r.Valid p)
    (xs : List Nat) (s : S) (entry : MaskEntry r xs s)
    (view : Mask.Span s (s.get 19) xs) (live : s.trap = false)
    (len : s.get 22 = xs.length) (pos : 0 < xs.length) :
    ∃ t, steps p (maskCost r xs.length) s = some t ∧ t.pc = r.tail.next ∧
      t.trap = false ∧ Mask.Frame s t ∧ Mask.acc t = measure xs := by
  by_cases short : xs.length < 8
  · obtain ⟨u,path,pc,ok,f,res⟩ := Mask.prepare p r v s (entry.pc.trans (if_pos short)) live
      0 xs (by omega) (by rw [entry.off];omega)
      (by intro h;subst xs;simp at pos) (by simpa using view)
    exact ⟨u,by rw [maskCost,if_pos short];exact path,pc,ok,f,
      by rw [res,entry.scalar short,merge_comm,merge_empty]⟩
  obtain ⟨seed,ptr,size⟩ := entry.vector (by omega)
  let n := xs.length/8*8
  have take : (xs.take n).length = n := by simp [Nat.min_eq_left (by unfold n;omega : n ≤ xs.length)]
  have drop : (xs.drop n).length = xs.length%8 := by rw [List.length_drop];unfold n;omega
  obtain ⟨t,path,pc,ok,f,res⟩ := Mask.result _ _ v s (xs.take n) (xs.drop n) (xs.length/8)
    take (by rw [List.take_append_drop];exact view) live
    (by rw [entry.pc,if_neg short,if_neg (by omega)]) seed ptr (size.trans take.symm)
    (by rw [← List.length_append,List.take_append_drop];exact len)
    (entry.off.trans take.symm)
  rw [List.take_append_drop] at res
  exact ⟨t,by rw [maskCost,if_neg short,← drop];exact path,pc,ok,f,res⟩

theorem reduce_run (p : Program) (r : Mask.Code) (v : r.Valid p) (e : Env)
    (z : Scatter.Target l) (xs : List Nat) (s : S) (pre : InputState z e xs s)
    (entry : MaskEntry r xs s) :
    ∃ t, steps p (maskCost r xs.length) s = some t ∧ t.pc = r.tail.next ∧
      InputState z e xs t ∧ Mask.Frame s t ∧ Mask.acc t = measure xs := by
  have cap := l.bound
  have len := pre.len
  have pos := pre.pos
  have view : Mask.Span s (s.get 19) xs := by
    rw [pre.base]
    refine ⟨by omega,?_⟩
    intro i hi
    rw [Mask.cells,S.read,Nat.mod_eq_of_lt (by omega : l.src+i*8 < M)]
    exact pre.keys i (by omega)
  have next (t : S) (live : t.trap = false) (f : Mask.Frame s t) : InputState z e xs t :=
    ⟨pre.pos,len,pre.dst,pre.bins,pre.tmp,pre.heap,pre.nonnull,pre.words,f.1.trans pre.ram,
      by rw [f.1];exact pre.keys,
      (f.2.2.2 19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans pre.base,
      (f.2.2.2 22 (by decide) (by decide) (by decide) (by decide) (by decide)).trans pre.size,live⟩
  obtain ⟨t,path,pc,ok,f,res⟩ := reduce_span p r v xs s entry view pre.live
    (pre.size.trans len.symm) (by omega)
  exact ⟨t,path,pc,next t ok f,f,res⟩

/-- A single instruction trace from either initialized mask loop to the
    first count loop. The allocation stubs are the ones in the interpreter. -/
theorem pipeline (img : Image) (e : Env) (b : Boot) (mask : Mask.Code) (sparse full : Route)
    (v : b.Valid img mask sparse full) (sp : sparse.Valid (program img e))
    (de : full.Valid (program img e)) (mc : mask.Valid (program img e))
    (z : Scatter.Target l) (xs : List Nat) (s : S) (pre : InputState z e xs s)
    (init : MaskEntry mask xs s) :
    let r := pickRoute sparse full xs
    ∃ u, steps (program img e) (maskCost mask xs.length + b.cost (dense xs) r l.len) s = some u ∧
      Control s u (allocations xs s) ∧ Entry r z (active xs) xs u (l.len/r.count.n) := by
  obtain ⟨t,path,pc,state,frame,acc⟩ := reduce_run _ _ mc e z xs s pre init
  obtain ⟨u,last,ctrl,h⟩ := connect img e b mask sparse full v sp de z xs t state pc acc
  exact ⟨u,by rw [steps_add,path];exact last,
    ⟨ctrl.sp.trans frame.2.1,by rw [ctrl.callsEq,allocations,frame.2.2.1];rfl,
      fun j a b => (ctrl.keep j a b).trans
        (frame.2.2.2 j (by omega) (by omega) (by omega) (by omega) (by omega))⟩,h⟩
end A64.ISA.Pass
