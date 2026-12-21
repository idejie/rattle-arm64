import A64CountLoop
namespace A64.ISA.Count
open A64.Data Radix

structure Input (r : Route) (l : Layout) (m : Word) (xs : List Nat) : Prop where
  size : xs.length = l.len
  words : ∀ x ∈ xs, x < M
  fits : ∀ x ∈ xs, digit r.stage m x < l.bins

def Bounded (r : Route) (s : S) := ∀ i, scratch r.n i → s.get i < M

theorem finish_bound (r : Route) (s : S) (h : Bounded r s) : Bounded r (finish r s) := by
  intro i hi
  have old := h i hi
  unfold scratch at hi
  have ni : i ≠ 31 := by omega
  simp [S.get,ni] at old
  by_cases e : r.n = 1 <;> simp [e] at hi
  all_goals
    simp [finish,latchOps,e,withPC,applyOp,S.ptr,S.put]
    split <;> simp [S.get,ni,Bank.retrieve,show 8 ≠ i by omega] <;>
      first | exact old | (simp [show 10 ≠ i by omega,show 11 ≠ i by omega];exact old)

/-- Registers used by the next dispatch, including the residue and stop index. -/
def Saved (n i : Nat) :=
  18 ≤ i ∨ (n ≠ 1 ∧ (i = 8 ∨ (n = 3 ∧ (i = 10 ∨ i = 11)) ∨
    (n ≠ 3 ∧ (i = 9 ∨ i = 12))))

def Carry (n : Nat) (s t : S) := ∀ i, Saved n i → t.get i = s.get i

theorem Carry.trans {n : Nat} {s u t : S} (a : Carry n s u) (b : Carry n u t) :
    Carry n s t := fun i h => (b i h).trans (a i h)

theorem finish_keep (r : Route) (u : S) (i : Nat) (hi : Saved r.n i) (w : r.n ≠ 3) :
    (finish r u).get i = u.get i := by
  unfold Saved at hi
  by_cases e : r.n = 1
  · simp [finish,latchOps,e,applyOp,withPC,S.put]
    split <;> simp [S.get,Bank.retrieve,show 8 ≠ i by omega]
  · simp [finish,latchOps,e,applyOp,withPC,S.put,S.ptr]
    split <;> simp [S.get,Bank.retrieve,show 10 ≠ i by omega,show 11 ≠ i by omega]

theorem group (p : Program) (r : Route) (cert : r.Valid p) (l : Layout)
    (m : Word) (xs : List Nat) (b : Buffers) (s : S) (input : Input r l m xs)
    (cursor : Cursor r l m s) (view : View l (source xs) b.1 s.ram)
    (len : r.n ≤ l.len) (bounded : ∀ i, scratch r.n i → s.get i < M) :
    ∃ t, steps p (r.ops.length+1) s = some t ∧
      Cursor r (l.drop r.n len) m t ∧ Bounded r t ∧ Carry r.n s t ∧
      View (l.drop r.n len) (source (xs.drop r.n))
        ((xs.take r.n).foldl (update false (digit r.stage m)) b).1 t.ram := by
  have size := input.size
  have width := cert.2.1
  have cfg := cursor.setup width len (source xs) (by
    intro i hi
    have hi' : i < xs.length := by omega
    simp [source,List.getElem?_eq_getElem hi']
    exact input.words _ (List.getElem_mem hi'))
  have copy := cert
  obtain ⟨_,_,_,_,legalOps,postOk',post',correct,log⟩ := copy
  have link : Match l (source xs) m r.n s.get (s.get 9) s (s.get,b) :=
    ⟨view,fun _ _ => rfl,bounded,fun _ _ _ => rfl,rfl,cursor.live⟩
  have safe : ∀ x ∈ accesses (source xs) m r.data (s.get,b), safeAddr l.bins x := by
    rw [log]
    intro x hx
    obtain ⟨i,hi,hx⟩ := List.mem_flatMap.mp hx
    have mem : i < xs.length := by simp at hi; omega
    have fits : digit r.stage m (source xs i) < l.bins := by
      simp [source,List.getElem?_eq_getElem mem]
      exact input.fits _ (List.getElem_mem mem)
    simp at hx
    rw [hx]
    exact expected_safe _ _ _ _ fits
  have mid := body _ _ _ _ _ cfg _ _ _ _ link legalOps safe cursor.low (decide (r.n = 1))
    (by intro he; exact (cursor.tail (of_decide_eq_true he)).2) postOk'
  simp only [post',decide_eq_true_eq] at mid
  obtain ⟨next,ram⟩ := latch r l m s _ cursor len _ _ mid
  have hv := mid.mem
  change View l (source xs) (executeWith s.get r.data (source xs) m b).1 _ at hv
  rw [correct,group_eq _ _ _ _ _ (by omega)] at hv
  refine ⟨_,?_,next,finish_bound r _ (fun i hi => by rw [mid.regs i hi]; exact mid.small i hi),?_,?_⟩
  · exact block_eq p r cert s (cursor.pc.trans (if_neg (by omega))) cursor.live
  · intro i hi
    rw [finish_keep r _ i hi (by omega)]
    by_cases a : i = 9
    · subst i; simp [Saved] at hi; simpa [hi] using mid.post
    · exact mid.keep _ (by unfold Saved at hi; unfold scratch;split <;> omega) a
  rw [ram]
  refine ⟨?_,hv.bins,hv.words,hv.frame⟩
  intro i hi
  change i < l.len - r.n at hi
  change _ = source (xs.drop r.n) i
  simp only [Layout.drop,show l.src+r.n*8+i*8 = l.src+(r.n+i)*8 by omega,
    hv.keys _ (by omega : r.n+i < l.len),source,List.getElem?_drop]

/-- Each taken back edge consumes a whole group, including all padded instructions.
    The modular counter handles negative bulk indices without signed assumptions. -/
theorem loop (p : Program) (r : Route) (cert : r.Valid p) (l : Layout) (m : Word)
    (xs : List Nat) (b : Buffers) (s : S) (input : Input r l m xs)
    (cursor : Cursor r l m s) (view : View l (source xs) b.1 s.ram)
    (bounded : Bounded r s) (k : Nat) (size : l.len = r.n*k) :
    ∃ t, steps p (k*(r.ops.length+1)) s = some t ∧ t.pc = r.exitPC ∧ t.trap = false ∧
      (∀ i, i < l.bins → t.ram.get (l.hist+i*8) =
        (xs.foldl (update false (digit r.stage m)) b).1 i) ∧
      Carry r.n s t ∧ Bounded r t ∧ (r.n ≠ 1 → t.get 10 = t.get 12 ∧ t.get 11 < M) ∧
      ∀ a, a < l.hist ∨ l.hist+l.bins*8 ≤ a → t.ram.get a = l.original.get a := by
  induction k generalizing s l xs b with
  | zero =>
    simp only [Nat.mul_zero] at size
    have empty := List.eq_nil_of_length_eq_zero (input.size.trans size)
    subst xs
    exact ⟨s,by simp [steps],cursor.pc.trans (if_pos size),cursor.live,view.bins,fun _ _ => rfl,bounded,
      fun e => by have h := cursor.bulk e; exact ⟨by simpa [size,Nat.mod_eq_of_lt h.2.2] using h.2.1,by rw [h.1]; exact Nat.mod_lt _ (by decide)⟩,view.frame⟩
  | succ k ih =>
    rw [Nat.mul_succ] at size
    have len : r.n ≤ l.len := by omega
    obtain ⟨u,path,cur,small,keep,v⟩ := group p r cert l m xs b s input cursor view len bounded
    have rest : Input r (l.drop r.n len) m (xs.drop r.n) :=
      ⟨by simp [Layout.drop,input.size],fun x hx => input.words x (List.mem_of_mem_drop hx),
        fun x hx => input.fits x (List.mem_of_mem_drop hx)⟩
    obtain ⟨t,steps',pc,live,bins,carry,bnd,stop,out⟩ := ih _ _ _ u rest cur v small (by simp [Layout.drop,size])
    refine ⟨t,?_,pc,live,?_,keep.trans carry,bnd,stop,out⟩
    · rw [Nat.succ_mul,Nat.add_comm,steps_add,path,Option.some_bind]; exact steps'
    · rw [← List.take_append_drop r.n xs,List.foldl_append]
      exact bins

theorem result (p : Program) (r : Route) (cert : r.Valid p) (l : Layout) (m : Word)
    (xs : List Nat) (h : Buffer) (s : S) (input : Input r l m xs)
    (cursor : Cursor r l m s) (view : View l (source xs) h s.ram)
    (bounded : Bounded r s) (k : Nat) (size : l.len = r.n*k)
    (safe : ∀ j, h j + Radix.count (digit r.stage m) xs j < M) :
    ∃ t, steps p (k*(r.ops.length+1)) s = some t ∧ t.pc = r.exitPC ∧ t.trap = false ∧
      (∀ i, i < l.bins → t.ram.get (l.hist+i*8) = h i + Radix.count (digit r.stage m) xs i) ∧
      Carry r.n s t ∧ Bounded r t ∧ (r.n ≠ 1 → t.get 10 = t.get 12 ∧ t.get 11 < M) ∧
      ∀ a, a < l.hist ∨ l.hist+l.bins*8 ≤ a → t.ram.get a = l.original.get a := by
  obtain ⟨t,path,pc,live,bins,carry,bnd,stop,out⟩ :=
    loop p r cert l m xs (h,fun _ => 0) s input cursor view bounded k size
  exact ⟨t,path,pc,live,fun i hi => (bins i hi).trans
    (A64.Data.count_eq _ xs (h,fun _ => 0) safe i),carry,bnd,stop,out⟩
end A64.ISA.Count
