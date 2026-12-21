import A64Meter
namespace A64.ISA

/-- Peel a non-final instruction. A successful longer block cannot pass
    through a branch or trap in its interior. -/
theorem peel (p : Program) (n pc : Nat) (x y : Op) (xs : List Op)
    (raw : block p (n+1) pc = some (x :: xs ++ [y])) :
    instruction p pc = some x ∧ terminal x = false ∧
    block p n ((pc+4)%M) = some (xs ++ [y]) := by
  cases ins : instruction p pc with
  | none => simp [block,ins] at raw
  | some op =>
    cases h : terminal op with
    | true => simp [block,ins,h] at raw
    | false =>
      cases rest : block p n ((pc+4)%M) with
      | none => simp [block,ins,h,rest] at raw
      | some tail =>
        simp [block,ins,h,rest] at raw
        obtain ⟨rfl,rfl⟩ := raw
        exact ⟨rfl,h,rfl⟩

theorem terminal_more (p : Program) (pc : Nat) (ops : List Op) (y : Op)
    (last : terminal y = true)
    (raw : block p (ops.length+1) pc = some (ops ++ [y]))
    (a : Nat) (enough : ops.length < a) :
    block p a pc = some (ops ++ [y]) := by
  induction ops generalizing pc a with
  | nil =>
    cases ins : instruction p pc with
    | none => simp [block,ins] at raw
    | some op =>
      have eq : op = y := by
        cases h : terminal op <;> simpa [block,ins,h] using raw
      subst op
      cases a with
      | zero => omega
      | succ => simp [block,ins,last]
  | cons x xs ih =>
    obtain ⟨ins,no,tail⟩ := peel _ _ _ _ _ _ raw
    cases a with
    | zero => omega
    | succ a =>
      simp only [List.length_cons] at enough
      simp [block,ins,no,ih _ tail a (by omega)]

theorem split_block (p : Program) (pre post : List Op) (y : Op) (s : S)
    (raw : block p ((pre++post).length+1) s.pc = some ((pre++post) ++ [y]))
    (small : s.pc+pre.length*4 < M) :
    block p pre.length s.pc = some pre ∧
    block p (post.length+1) (pre.foldl applyOp s).pc = some (post++[y]) ∧
    (pre.foldl applyOp s).pc = s.pc+pre.length*4 ∧ (pre.foldl applyOp s).trap = s.trap := by
  induction pre generalizing s with
  | nil => simpa [block] using raw
  | cons x xs ih =>
    obtain ⟨ins,no,tail⟩ := peel p ((xs++post).length+1) s.pc x y (xs++post) raw
    obtain ⟨next,flag⟩ := fallthrough s x no
    simp only [List.length_cons] at small
    rw [Nat.mod_eq_of_lt (by omega : s.pc+4 < M)] at next
    rw [Nat.mod_eq_of_lt (by omega : s.pc+4 < M),← next] at tail
    obtain ⟨first,rest,pc,live⟩ := ih (applyOp s x) tail (by omega)
    refine ⟨?_,rest,?_,live.trans flag⟩
    · rw [next] at first
      simp [block,ins,no,Nat.mod_eq_of_lt (by omega : s.pc+4 < M),first]
    · rw [List.foldl_cons,List.length_cons,pc,next];omega

/-- Bridge a physical basic block, including arbitrarily many 64-op cuts,
    to the executable runner. The exit PC is strictly past each cut. -/
theorem execute_block (p : Program) (ops : List Op) (y : Op) (s t u : S) (pc k : Nat)
    (live : s.trap = false) (last : terminal y = true)
    (raw : block p (ops.length+1) s.pc = some (ops ++ [y]))
    (endPC : pc = s.pc + (ops.length+1)*4) (small : pc < M)
    (path : steps p (ops.length+1) s = some u) (rest : Execution p pc u t k) :
    Execution p pc s t (ops.length+1+k) := by
  have active : (s.trap || s.pc == pc) = false := by simp [live];omega
  by_cases h : ops.length < 64
  · have sim := simulate p _ s _ live raw
    rw [List.length_append,List.length_singleton,path] at sim
    cases sim
    have res := Execution.chunk active (terminal_more _ _ _ _ last raw 64 h) rest
    simpa using res
  · let a := ops.take 64
    let b := ops.drop 64
    have ha : a.length = 64 := by simp [a];omega
    have hb : b.length = ops.length-64 := by simp [b]
    have eq : a++b = ops := List.take_append_drop _ _
    have raw' : block p ((a++b).length+1) s.pc = some ((a++b) ++ [y]) := by rw [eq];exact raw
    obtain ⟨first,tail,next,flag⟩ := split_block p a b y s raw' (by omega)
    rw [show ops.length+1 = a.length+(b.length+1) by omega,steps_add,
      simulate _ _ _ _ live first,Option.some_bind] at path
    have more := execute_block p b y _ t u pc k (flag.trans live) last tail (by omega) small path rest
    rw [ha] at first
    rw [show ops.length+1+k = a.length+(b.length+1+k) by omega]
    exact .chunk active first more
termination_by ops.length
decreasing_by simp [List.length_drop];omega

namespace Count
open A64.Data Radix

def Route.Fits (img : Image) (r : Route) :=
  r.pc + (r.ops.length+1)*4 < M ∧ r.ops.length+1 ≤ img.words.size

theorem exit_eq (r : Route) (fit : r.pc+(r.ops.length+1)*4 < M) :
    r.exitPC = r.pc+(r.ops.length+1)*4 := by
  unfold Route.exitPC bump
  rw [Nat.mod_eq_of_lt (by omega : r.pc+r.ops.length*4 < M),
    Nat.mod_eq_of_lt (by omega : r.pc+r.ops.length*4+4 < M)]
  omega

theorem execution (p : Program) (r : Route) (cert : r.Valid p)
    (fit : r.pc+(r.ops.length+1)*4 < M) (l : Layout) (m : Word)
    (xs : List Nat) (b : Buffers) (s : S) (input : Input r l m xs)
    (cursor : Cursor r l m s) (view : View l (source xs) b.1 s.ram)
    (bounded : Bounded r s) (k : Nat) (size : l.len = r.n*k) :
    ∃ t, Execution p r.exitPC s t (k*(r.ops.length+1)) := by
  induction k generalizing s l xs b with
  | zero =>
    have e := cursor.pc.trans (if_pos (by simpa using size))
    rw [Nat.zero_mul]
    exact ⟨s,.done _ (by simp [e])⟩
  | succ k ih =>
    have width := cert.2.1
    rw [Nat.mul_succ] at size
    have len : r.n ≤ l.len := by omega
    obtain ⟨u,path,cur,small,_,v⟩ := group p r cert l m xs b s input cursor view len bounded
    have rest : Input r (l.drop r.n len) m (xs.drop r.n) :=
      ⟨by simp [Layout.drop,input.size],fun x hx => input.words x (List.mem_of_mem_drop hx),
        fun x hx => input.fits x (List.mem_of_mem_drop hx)⟩
    obtain ⟨t,trace⟩ := ih _ _ _ u rest cur v small (by simp [Layout.drop,size])
    have pc : s.pc = r.pc := cursor.pc.trans (if_neg (by omega))
    have raw := cert.2.2.1
    have exit := exit_eq r fit
    rw [Nat.succ_mul,Nat.add_comm]
    exact ⟨t,execute_block p r.ops (.test r.pc 1) s t u _ _ cursor.live rfl
      (by rw [pc];exact raw) (by rw [pc,exit]) (by omega) path trace⟩

/-- No successful-run hypothesis. The cursor and memory invariant imply
    termination in the executable interpreter as well as the small steps. -/
theorem budget_result (img : Image) (e : Env) (r : Route)
    (cert : r.Valid (program img e)) (fit : r.Fits img) (l : Layout) (m : Word)
    (xs : List Nat) (h : Buffer) (s : S) (input : Input r l m xs)
    (cursor : Cursor r l m s) (view : View l (source xs) h s.ram)
    (bounded : Bounded r s) (k : Nat) (size : l.len = r.n*k)
    (safe : ∀ j, h j + Radix.count (digit r.stage m) xs j < M) :
    k*(r.ops.length+1) < sortBudget img l.len ∧
    ∃ t, run (program img e) r.exitPC (sortBudget img l.len) s = some t ∧
      steps (program img e) (k*(r.ops.length+1)) s = some t ∧ t.pc = r.exitPC ∧ t.trap = false ∧
      (∀ i, i < l.bins → t.ram.get (l.hist+i*8) = h i + Radix.count (digit r.stage m) xs i) ∧
      ∀ a, a < l.hist ∨ l.hist+l.bins*8 ≤ a → t.ram.get a = l.original.get a := by
  have limit : k*(r.ops.length+1) < sortBudget img l.len := by
    have width := cert.2.1
    have le : k ≤ l.len := by rcases width with a|a|a <;> rw [a] at size <;> omega
    rw [Nat.mul_comm]
    dsimp only [sortBudget]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul fit.2
      (show k ≤ 1+l.len+max 2048 (min l.len 65536) by omega)) (by omega)
  obtain ⟨u,trace⟩ := execution _ _ cert fit.1 _ _ _ (h,fun _ => 0) _ input cursor view bounded k size
  obtain ⟨hs,hr⟩ := trace.enough _ limit
  obtain ⟨t,ht,pc,live,bins,_,_,_,frame⟩ := result _ _ cert _ _ _ _ _ input cursor view bounded k size safe
  rw [hs] at ht
  cases ht
  exact ⟨limit,u,hr,hs,pc,live,bins,frame⟩

end Count
end A64.ISA
