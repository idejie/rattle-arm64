import A64ScatterLoop
namespace A64.ISA.Scatter
open Count A64.Data Radix

variable {l : Count.Layout}

structure Memory (z : Target l) (xs : List Nat) (b : Buffers) (s : S) : Prop where
  sourceView : View (snapshot l s.ram) (source xs) b.1 s.ram
  output : Output z b.2 s.ram

theorem iteration (p : Program) (r : Count.Route) (cert : Valid p r) (z : Target l)
    (m : Word) (xs : List Nat) (b : Buffers) (s : S) (input : Input r l m xs)
    (cursor : Cursor r z m s) (view : Memory z xs b s)
    (safe : WritesInBounds (digit r.stage m) z.len xs b.1)
    (len : r.n ≤ l.len) (bounded : Bounded r s) :
    let next := (xs.take r.n).foldl (update true (digit r.stage m)) b
    ∃ t, steps p (r.ops.length+1) s = some t ∧ Cursor r (z.drop r.n len) m t ∧
      Bounded r t ∧ Carry r.n s t ∧ Memory (z.drop r.n len) (xs.drop r.n) next t ∧
      WritesInBounds (digit r.stage m) z.len (xs.drop r.n) next.1 := by
  have size := input.size
  have width := cert.2.1
  have cfg := cursor.config width len (source xs) (by
    intro i hi
    have hi' : i < xs.length := by omega
    simp [source,List.getElem?_eq_getElem hi']
    exact input.words _ (List.getElem_mem hi'))
  obtain ⟨ok,correct,log,ordered⟩ := cert.2.2.2.2
  have link : StateAt z (source xs) m r.n s.get false s (s.get,b) :=
    ⟨⟨view.sourceView,fun _ _ => rfl,bounded,fun _ _ _ => by simp [regs],by simp [pointer],cursor.live⟩,view.output⟩
  have hist : ∀ x ∈ accesses (source xs) m r.data (s.get,b), safeAddr l.bins x := by
    rw [log]
    intro x hx
    obtain ⟨i,hi,hx⟩ := List.mem_flatMap.mp hx
    have mem : i < xs.length := by simp at hi;omega
    have fits : digit r.stage m (source xs i) < l.bins := by
      simp [source,List.getElem?_eq_getElem mem]
      exact input.fits _ (List.getElem_mem mem)
    simp at hx
    rw [hx]
    exact expected_safe _ _ _ _ fits
  obtain ⟨writes,rem⟩ := safe_split _ _ (by have := z.bound;omega) _ _ safe r.n
  have out : ∀ x ∈ stores (source xs) m r.data (s.get,b), x.1 < z.len := by
    rw [ordered,take_eq _ _ (by omega)]
    exact writes
  have mid := body cfg _ _ _ _ link ok hist cursor.low out
  obtain ⟨next,ram⟩ := advance r z m s _ cursor width len _ _ mid
  have hv := mid.core.mem
  have dst := mid.out
  change View _ (source xs) (executeWith s.get r.data (source xs) m b).1 _ at hv
  change Output z (executeWith s.get r.data (source xs) m b).2 _ at dst
  rw [correct,group_eq _ _ _ _ _ (by omega)] at hv dst
  refine ⟨_,?_,next,bound r _ (fun i hi => by rw [mid.core.regs i hi];exact mid.core.small i hi),?_,?_,rem⟩
  · exact physical p r cert s (cursor.pc.trans (if_neg (by omega))) cursor.live
  · intro i hi
    have h (u : S) : (leave r u).get i = u.get i := by
        by_cases e : r.n = 3
        · simp [leave,control,e,applyOp,withPC,S.ptr,S.put]
          unfold Saved at hi
          split <;> simp [S.get,Bank.retrieve,show 9 ≠ i by omega]
        · simpa only [leave,control,if_neg e,finish] using finish_keep r u i hi e
    rw [h]
    unfold Saved at hi
    by_cases a : i = 9
    · subst i; have ne : r.n ≠ 1 := by omega
      simpa [pointer,ne] using mid.core.post
    · rw [mid.core.keep i (by unfold scratch;split <;> omega) a]
      unfold regs;split <;> simp [put] <;> omega
  constructor
  · rw [ram]; refine ⟨?_,hv.bins,hv.words,fun _ _ => rfl⟩
    intro i hi
    change i < l.len-r.n at hi
    have key := hv.keys (r.n+i) (by simp only [snapshot];omega)
    simpa [Target.drop,snapshot,Count.Layout.drop,source,List.getElem?_drop,Nat.add_mul,
      Nat.add_assoc] using key
  · rw [ram]; exact ⟨dst.cells,dst.frame⟩

/-- Execution keeps the exact instruction count even when a padded loop
    spans several runner chunks. No run or reference equality is assumed. -/
theorem loop (p : Program) (r : Count.Route) (cert : Valid p r)
    (fit : r.pc+(r.ops.length+1)*4 < M) (z : Target l) (m : Word)
    (xs : List Nat) (b : Buffers) (s : S) (input : Input r l m xs)
    (cursor : Cursor r z m s) (view : Memory z xs b s)
    (safe : WritesInBounds (digit r.stage m) z.len xs b.1)
    (bounded : Bounded r s) (k : Nat) (size : l.len = r.n*k) :
    let final := xs.foldl (update true (digit r.stage m)) b
    ∃ t, Execution p r.exitPC s t (k*(r.ops.length+1)) ∧ t.pc = r.exitPC ∧
      t.trap = false ∧ (∀ i, i < l.bins → t.ram.get (l.hist+i*8) = final.1 i) ∧
      Output z final.2 t.ram ∧ Carry r.n s t ∧ Bounded r t ∧
      (r.n = 3 → t.get 9 = t.get 11 ∧ t.get 12 < M) ∧
      (r.n = 5 → t.get 10 = t.get 12 ∧ t.get 11 < M) := by
  induction k generalizing s l xs b with
  | zero =>
    simp only [Nat.mul_zero] at size
    have empty := List.eq_nil_of_length_eq_zero (input.size.trans size)
    subst xs
    have stop := cursor.pc.trans (if_pos size)
    rw [Nat.zero_mul]
    exact ⟨s,.done _ (by simp [stop]),stop,cursor.live,view.sourceView.bins,view.output,
      fun _ _ => rfl,bounded,fun e => ⟨by simpa [size] using (cursor.three e).2.1.symm,
        by rw [(cursor.three e).1];exact Nat.mod_lt _ (by decide)⟩,
      fun e => by have h := cursor.five e; exact ⟨by simpa [size,Nat.mod_eq_of_lt h.2.2] using h.2.1,
        by rw [h.1];exact Nat.mod_lt _ (by decide)⟩⟩
  | succ k ih =>
    rw [Nat.mul_succ] at size
    have width := cert.2.1
    have len : r.n ≤ l.len := by omega
    obtain ⟨u,path,cur,small,keep,v,rem⟩ := iteration p r cert z m xs b s input cursor view safe len bounded
    have rest : Input r (l.drop r.n len) m (xs.drop r.n) :=
      ⟨by simp [Count.Layout.drop,input.size],fun x hx => input.words x (List.mem_of_mem_drop hx),
        fun x hx => input.fits x (List.mem_of_mem_drop hx)⟩
    obtain ⟨t,trace,pc,live,bins,out,f,bnd,three,five⟩ := ih _ _ _ u rest cur v rem small
      (by simp [Count.Layout.drop,size])
    have start : s.pc = r.pc := cursor.pc.trans (if_neg (by omega))
    have exit := exit_eq r fit
    rw [Nat.succ_mul,Nat.add_comm]
    have whole := execute_block p r.ops (.test r.pc 1) s t u _ _ cursor.live rfl
      (by rw [start];exact cert.2.2.1) (by rw [start,exit]) (by omega) path trace
    have combine : xs.foldl (update true (digit r.stage m)) b =
        (xs.drop r.n).foldl (update true (digit r.stage m))
          ((xs.take r.n).foldl (update true (digit r.stage m)) b) := by
      rw [← List.foldl_append,List.take_append_drop]
    rw [combine]
    exact ⟨t,whole,pc,live,bins,⟨out.cells,out.frame⟩,keep.trans f,bnd,three,five⟩

end A64.ISA.Scatter
