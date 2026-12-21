import A64Alloc
namespace A64.ISA.Pass
open A64.Data Radix Count

structure Init where
  alloc : CallSite
  fixup : Piece
  head : Head

structure Boot where
  tmp : CallSite
  choose : Piece
  sparse : Init
  dense : Init

def Boot.pick (b : Boot) (mode : Bool) := if mode then b.dense else b.sparse

def histOps (mode : Bool) : List Op :=
  if mode then [.left 25 8 3,.addImm 1 25 8,.literal 0 1] else [.literal 0 1,.literal 1 16384]

def fixOps (mode : Bool) : List Op :=
  [.logic 21 31 0 1,.literal 10 0,.sub (if mode then 24 else 23) 22 1 true false]

def Init.Valid (p : Program) (i : Init) (r : Route) (mode : Bool) (stub : Nat) :=
  i.alloc.Valid p (histOps mode) stub ∧ i.alloc.check.next = i.fixup.pc ∧
  i.fixup.Valid p (fixOps mode) [] ∧ i.fixup.endPC = i.head.branch.pc ∧
  i.head.Body p r (firstOps (if mode then 24 else 23)) ∧
  r.count.n = 6 ∧ r.count.stage = (if mode then 6 else 0) ∧
  r.store.stage = r.count.stage ∧ r.link.scan.dense = mode ∧
  (mode = false → [r.count,r.rest,r.store,r.tail].all (fun a => !(a.data.any usesLow)) = true)

def Boot.Valid (img : Image) (b : Boot) (mask : Mask.Code) (sparse full : Route) :=
  let p := program img ⟨0,0,fun _ => 0⟩
  mask.tail.next = b.tmp.call.pc ∧ b.tmp.Valid p tmpOps img.malloc ∧
  b.tmp.check.next = b.choose.pc ∧
  b.choose.Valid p (maskOps++chooseOps) [.test b.dense.alloc.call.pc 3] ∧
  b.choose.next = b.sparse.alloc.call.pc ∧
  b.sparse.Valid p sparse false img.calloc ∧ b.dense.Valid p full true img.calloc ∧
  fetch img img.malloc = none ∧ fetch img img.calloc = none ∧ img.calloc ≠ img.malloc

def Boot.cost (b : Boot) (mode : Bool) (r : Route) (len : Nat) :=
  let i := b.pick mode
  b.tmp.cost+(b.choose.body.length+1)+i.alloc.cost+i.fixup.body.length+i.head.cost r len

/-- x27 and x28 stay live across the body. The other saved registers
    are restored from the stack. Calls are recorded newest first. -/
structure Control (s t : S) (calls : List Call) : Prop where
  sp : t.sp = s.sp
  callsEq : t.calls = calls
  keep : ∀ j, 27 ≤ j → j ≤ 28 → t.get j = s.get j

def scratchOp : Op → Bool
  | .logic d .. | .field d .. | .select d .. | .literal d .. | .left d .. | .addImm d .. => d < 27
  | .sub d _ _ _ f => d < 27 || (d == 31 && f)
  | .ccmp .. => true
  | _ => false

theorem control_fold {s t : S} {cs : List Call} (h : Control s t cs)
    (ops : List Op) (safe : ops.all scratchOp = true) :
    Control s (ops.foldl applyOp t) cs := by
  induction ops generalizing t with
  | nil => exact h
  | cons op rest ih =>
    simp only [List.all_cons,Bool.and_eq_true] at safe
    apply ih _ safe.2
    have ok := safe.1
    obtain ⟨a,b,c⟩ := h
    cases op <;> simp [scratchOp] at ok
    all_goals try (have aux : _ ∨ _ := ok;rcases aux with h|⟨rfl,rfl⟩)
    all_goals constructor
    all_goals try (intro j lo hi;rw [← c j lo hi])
    all_goals simp (disch := omega) [applyOp,S.get,S.ptr,S.put,Bank.retrieve,a,b,if_neg]
    all_goals split <;> simp (disch := omega) [Bank.retrieve,a,b,if_neg]

structure Chosen (s u : S) (xs : List Nat) (e : Env) : Prop where
  live : u.trap = false
  ram : u.ram = s.ram
  base : u.get 19 = s.get 19
  dest : u.get 20 = e.tmp
  len : u.get 22 = xs.length
  mask : u.get 23 = (unionMask xs).toNat
  low : u.get 26 = (unionMask xs).toNat%2^32
  peak : u.get 8 = top xs
  ctrl : Control s u (.malloc (xs.length*8) :: s.calls)

theorem choose_run (img : Image) (e : Env) (b : Boot) (mask : Mask.Code) (sparse full : Route)
    (v : b.Valid img mask sparse full) (xs : List Nat) (s : S) (pc : s.pc = mask.tail.next)
    (live : s.trap = false) (meas : Mask.acc s = measure xs) (len : s.get 22 = xs.length)
    (pos : 0 < xs.length) (cap : xs.length*8 < M) (tmp : 0 < e.tmp) (bound : e.tmp < M) :
    ∃ t, steps (program img e) (b.tmp.cost+(b.choose.body.length+1)) s = some t ∧
      t.pc = (b.pick (dense xs)).alloc.call.pc ∧ Chosen s t xs e := by
  obtain ⟨start,alloc,loc,code,exit,_,_,missing,_⟩ := v
  unfold CallSite.Valid Piece.Valid at alloc
  unfold Piece.Valid at code
  simp only [block_ext (program img ⟨0,0,fun _ => 0⟩) (program img e) rfl] at alloc code
  obtain ⟨u,path,back,ok,ram,keep,sp,calls,ptr⟩ := malloc img e _ s alloc missing (pc.trans start)
    live (by omega) (by omega) tmp bound
  have acc : Mask.acc u = measure xs := by
    unfold Mask.acc at *
    rw [keep 21 (by decide) (by decide),keep 23 (by decide) (by decide)];exact meas
  have next := Piece.exec code (back.trans loc) ok
  have h := selection u _ acc (by omega) ((keep 22 (by decide) (by decide)).trans len)
  have ctrl : Control s ((maskOps++chooseOps).foldl applyOp u) (.malloc (xs.length*8) :: s.calls) := by
    rw [len] at calls
    exact control_fold ⟨sp,calls,fun j a b => keep j (by omega) (by omega)⟩ _ (by decide)
  generalize (maskOps++chooseOps).foldl applyOp u = t at next h ctrl
  obtain ⟨flag,peak,low,n,base,dst,m,alive,mem⟩ := h
  refine ⟨_,by rw [steps_add,path,Option.some_bind];exact next,?_⟩
  have out : Chosen s t xs e := ⟨alive.trans ok,mem.trans ram,
    base.trans (keep 19 (by decide) (by decide)),dst.trans ptr,n,m,low,peak,ctrl⟩
  cases mode : dense xs <;> simp [Boot.pick,applyOp,withPC,flag,mode,← exit,Piece.next]
  all_goals exact ⟨out.live,out.ram,out.base,out.dest,out.len,out.mask,out.low,out.peak,⟨ctrl.sp,ctrl.callsEq,ctrl.keep⟩⟩

theorem dense_cap (xs : List Nat) (h : dense xs = true) :
    top xs < 65536 ∧ top xs < xs.length := by
  rw [top,peak_eq];exact of_decide_eq_true h

theorem hist_args (s u : S) (xs : List Nat) (e : Env) (h : Chosen s u xs e) :
    let t := (histOps (dense xs)).foldl applyOp u
    t.get 0 = 1 ∧ t.get 1 = numBins xs*8 ∧ t.trap = false ∧ t.ram = s.ram ∧
    t.get 19 = s.get 19 ∧ t.get 20 = e.tmp ∧ t.get 22 = xs.length ∧
    t.get 23 = (unionMask xs).toNat ∧ t.get 26 = (unionMask xs).toNat%2^32 ∧
    (dense xs = true → t.get 25+8 = numBins xs*8) := by
  obtain ⟨live,ram,src,dst,len,m,low,peak,ctrl⟩ := h
  simp [S.get] at src dst len m low peak
  cases mode : dense xs
  · simp [histOps,numBins,mode,applyOp,S.get,S.put,Bank.retrieve,M,live,ram,src,dst,len,m,low]
  · have := dense_cap xs mode
    simp [histOps,numBins,mode,applyOp,S.get,S.base,S.ptr,S.put,Bank.retrieve,M,live,ram,
      src,dst,len,m,low,peak]
    omega
end A64.ISA.Pass
