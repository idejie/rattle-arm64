import A64Pipeline
namespace A64.ISA.Pass
open A64.Data Radix Count

abbrev Series := List (Bridge × Route)

def Sequence (img : Image) (p : Program) (base : Nat) (r : Route) : Series → Prop
  | [] => r.Valid p ∧ r.Silent ∧ r.count.stage = base ∧ r.store.stage = base
  | (b,next)::rest => r.Valid p ∧ r.Silent ∧ r.count.stage = base ∧ r.store.stage = base ∧
      b.Valid img r next ∧ Sequence img p (base+1) next rest

theorem sequence_head {img : Image} {p : Program} {base : Nat} {r : Route} {rest : Series}
    (v : Sequence img p base r rest) : r.Valid p ∧ r.count.stage = base :=
  by cases rest <;> simp only [Sequence] at v <;> exact ⟨v.1,v.2.2.1⟩

theorem sequence_store {img : Image} {p : Program} {base : Nat} {r : Route} {rest : Series}
    (v : Sequence img p base r rest) : r.store.stage = base := by
  cases rest <;> simp only [Sequence] at v
  · exact v.2.2.2
  · exact v.2.2.2.1

def cost (len bins : Nat) (r : Route) : Series → Nat
  | [] => r.cost (len/r.count.n) bins len
  | (b,next)::rest => r.cost (len/r.count.n) bins len + b.cost next len + cost len bins next rest

def stop (len : Nat) (r : Route) : Series → Nat
  | [] => r.endPC len
  | (_,next)::rest => stop len next rest

def output (src dst : Nat) : Series → Nat
  | [] => dst
  | _::rest => output dst src rest

theorem bucket_ext (x y : Nat → Nat) (xs : List Nat) (eq : ∀ a ∈ xs, x a = y a) (n : Nat) :
    buckets x xs n = buckets y xs n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [buckets,buckets,ih]
    congr 1
    exact List.filter_congr fun a ha => by rw [eq a ha]

def Protected {l : Count.Layout} (z : Scatter.Target l) (a : Nat) :=
  Scatter.outside z a ∧ (a < l.src ∨ l.src+l.len*8 ≤ a)

def resets (hist bins n : Nat) := List.replicate n (Call.bzero hist (bins*8))

theorem series_run (img : Image) (e : Env) (xs : List Nat) (m : Word)
    (key : Nat → Nat) (radix base : Nat) (hr : 0 < radix)
    (valid : ∀ x ∈ xs, x < M) (scratch : Nat → Buffer) (rest : Series)
    (i : Nat) (r : Route) (chain : Sequence img (program img e) (base+i) r rest)
    {l : Count.Layout} (z : Scatter.Target l) (s : S)
    (pre : Entry r z m (countingPasses key radix xs scratch i) s (l.len/r.count.n))
    (maxBins : l.bins ≤ 65536)
    (digits : ∀ j, i ≤ j → j ≤ i+rest.length → ∀ x, x < M →
      digit (base+j) m x = key x/radix^j%radix ∧ key x/radix^j%radix < l.bins) :
    ∃ t, steps (program img e) (cost l.len l.bins r rest) s = some t ∧
      t.pc = stop l.len r rest ∧ t.trap = false ∧ SafeRegs s t ∧
      t.sp = s.sp ∧ t.calls = resets l.hist l.bins rest.length ++ s.calls ∧
      (∀ a, Protected z a → t.ram.get a = l.original.get a) ∧
      array t.read (output l.src z.dst rest) l.len = countingPasses key radix xs scratch (i+rest.length+1) := by
  induction rest generalizing i r l s
  all_goals
    have v := (sequence_head chain).1
    have atStage := sequence_store chain
    let ys := countingPasses key radix xs scratch i
    let d := digit r.store.stage m
    have perm : ys.Perm xs := by
      unfold ys;rw [countingPasses_eq _ _ _ _ _ hr];exact passes_perm _ _ hr _ _
    have stepEq : values z d ys = countingPasses key radix xs scratch (i+1) := by
      have good (x : Nat) (hx : x ∈ ys) := digits i (Nat.le_refl _) (Nat.le_add_right _ _) x (valid x (perm.mem_iff.mp hx))
      have eq (x : Nat) (hx : x ∈ ys) : d x = key x/radix^i%radix := by
        unfold d;rw [atStage];exact (good x hx).1
      have fits (x : Nat) (hx : x ∈ ys) : d x < l.bins := by rw [eq x hx];exact (good x hx).2
      rw [values,countingPasses,counting_eq _ _ _ _ fits,
        counting_eq _ _ _ l.bins (fun x hx => (good x hx).2)]
      exact bucket_ext _ _ ys eq _
    have silent : r.Silent := by simp only [Sequence] at chain;exact chain.2.1
    obtain ⟨t,trace,pc,live,high,out⟩ := result _ _ (silent_valid v silent) z m _ s _ pre
    obtain ⟨path,sp,calls⟩ := quiet_steps trace
  case nil =>
    refine ⟨t,path,pc,live,fun j hj _ => high j hj,sp,calls,fun a ha => out.2.1.frame a ha.1,?_⟩
    simp only [output,List.length_nil,Nat.add_zero,← stepEq]
    have len : ys.length = l.len := pre.data.size
    have same := pre.same
    apply List.ext_getElem
    · simp [array,values,countingPass,len]
    intro j hj _
    simp [array] at hj
    have := z.bound
    simp [array,values,countingPass,S.read,Nat.mod_eq_of_lt (by omega : z.dst+j*8 < M)]
    exact out.2.1.cells j (by omega)
  case cons pair rest ih =>
    obtain ⟨b,next⟩ := pair
    rw [Sequence] at chain
    obtain ⟨_,_,_,_,link,remaining⟩ := chain
    obtain ⟨nv,stage⟩ := sequence_head remaining
    have fits (x : Nat) (hx : x ∈ ys) : digit next.count.stage m x < l.bins := by
      have h := digits (i+1) (by omega) (by simp) x (valid x (perm.mem_iff.mp hx))
      rw [stage,Nat.add_assoc,h.1];exact h.2
    obtain ⟨u,edge,regs,sp1,c1,f1,entry⟩ := handoff img e _ _ _ link nv z m _ s _ pre maxBins fits t pc live high out
    rw [stepEq] at entry
    rw [Nat.add_assoc] at remaining
    obtain ⟨w,run,exit,ok,save,sp2,c2,f2,arr⟩ := ih _ _ remaining _ u entry maxBins
      (fun j lo hi => digits j (by omega) (by simp only [List.length_cons];omega))
    refine ⟨w,?_,exit,ok,fun j lo hi => (save j lo hi).trans (regs j lo hi),
      sp2.trans (sp1.trans sp),?_,?_,?_⟩
    · rw [cost,steps_add,steps_add,path,Option.some_bind,edge];exact run
    · rw [c2,c1,calls]
      simp only [swap,resets,List.length_cons,List.replicate_succ',List.append_assoc,List.cons_append,List.nil_append]
    · intro a ha
      have other : Protected (flip z u.ram pre.same) a :=
        ⟨⟨ha.1.1,ha.2⟩,by simp only [flip,swap,← pre.same];exact ha.1.2⟩
      exact (f2 a other).trans ((f1 a ha.1.1).trans (out.2.1.frame a ha.1))
    · rw [List.length_cons,show i+(rest.length+1)+1 = i+1+rest.length+1 by omega];exact arr
end A64.ISA.Pass
