import A64EdgeAlloc
namespace A64.ISA.Mesh
open Closure Pass A64.Data

structure Builder where
  site : CallSite
  save : Piece
  init : Piece
  loop : EdgeCode
  full : Piece
  empty : Piece
  sort : Nat
  fault : Piece

structure Builder.Valid (b : Builder) (p : Program) (stub : Nat) : Prop where
  alloc : b.site.Valid p allocOps stub
  stop : BreakAt p b.fault
  fail : b.site.fail = b.fault.pc
  next : b.site.check.next = b.save.pc
  start : b.save.Valid p saveBuffer [.zero b.empty.pc 22]
  initPC : b.save.next = b.init.pc
  init : b.init.Valid p initEdges []
  checkPC : b.init.endPC = b.loop.check.pc
  loop : b.loop.Valid p
  bounds : b.loop.fault = b.fault.pc
  fullPC : b.loop.ca.next = b.full.pc
  full : b.full.Valid p (sortArgs false) [.branch b.sort true]
  empty : b.empty.Valid p (sortArgs true) [.branch b.sort true]

structure Storage (s : S) (a n : Nat) : Prop where
  aligned : a%8 = 0
  cap : a+bytes n < M
  source : Apart (s.get 0) (n*12) a (n*24)
  stack : a+n*24 ≤ s.sp ∨ s.sp+48 ≤ a

structure Transfer (b : Builder) (s t : S) (a : Nat) (xs : List Triangle) : Prop where
  pc : t.pc = b.sort
  lr : t.get 30 = (if xs = [] then b.empty.next else b.full.next)
  live : t.trap = false
  sp : t.sp = s.sp
  calls : t.calls = .malloc (bytes xs.length)::s.calls
  base : t.get 0 = a
  count : t.get 1 = xs.length*3
  savedPtr : t.get 19 = a
  savedCount : t.get 20 = xs.length*3
  data : Data.array t.read a (xs.length*3) = edges xs
  outside : ∀ j, j < M → (j < a ∨ a+xs.length*24 ≤ j) → t.read j = s.read j

theorem finish (b : Builder) (p : Program) (v : b.Valid p stub)
    (s u : S) (a : Nat) (xs : List Triangle)
    (live : u.trap = false) (sp : u.sp = s.sp) (log : u.calls = .malloc (bytes xs.length)::s.calls)
    (base : u.get 19 = a) (mem : u.ram = fill s.ram a (edges xs))
    (cap : a+xs.length*24 < M) (pc : u.pc = if xs = [] then b.empty.pc else b.full.pc)
    (size : xs ≠ [] → u.get 11+3 = xs.length*3) :
    ∃ t, Runs p u t ∧ Transfer b s t a xs := by
  let part := if xs = [] then b.empty else b.full
  have block : part.Valid p (sortArgs (decide (xs = []))) [.branch b.sort true] := by
    by_cases z : xs = []
    · simpa [part,z] using v.empty
    · simpa [part,z] using v.full
  have h := sort_step part u (decide (xs = [])) b.sort a xs.length base (by omega)
    (by omega) (by simpa using size)
  have run := hop (s := u) block (by rw [pc];unfold part;split <;> rfl) live
  generalize after _ _ _ _ = t at run h
  obtain ⟨pt,at',nt,st,ct,lr,sp',mt,lt,ok⟩ := h
  have data := filled cap (mt.trans mem)
  refine ⟨t,run,pt,?_,ok.trans live,sp'.trans sp,lt.trans log,at',nt,st,ct,data.1,data.2⟩
  rw [lr];unfold part;split <;> rfl

theorem construct (b : Builder) (p : Program) (v : b.Valid p stub)
    (s w : S) (a : Nat) (xs : List Triangle)
    (pc : w.pc = b.save.pc) (res : Reserved s w xs.length a)
    (ptr : s.get 0 < M) (data : Slice s (s.get 0) xs) (storage : Storage s a xs.length) :
    ∃ t, Runs p w t ∧ Transfer b s t a xs := by
  have cap := storage.cap
  unfold bytes at cap
  split at cap <;> rename_i h
  · have nil := List.length_eq_zero_iff.mp h
    subst xs
    have r := hop v.start pc res.live
    have q := save_step b.save b.empty.pc w a 0 res.ptr res.len (by omega)
    have keep : Reserved s (after b.save saveBuffer (.zero b.empty.pc 22) w) 0 a := by
      rw [zero_pc]
      refine ⟨res.live,res.sp,res.ram,res.calls,?_,?_,?_,?_⟩
      all_goals simp [withPC,saveBuffer,applyOp,S.get,S.put,Bank.retrieve]
      all_goals first | exact res.ptr | exact res.src | exact res.len | exact res.total
    generalize after _ _ _ _ = u at r q keep
    obtain ⟨t,path,out⟩ := finish b p v s u a [] keep.live keep.sp keep.calls q.2.1 keep.ram
      (by simp;omega) (by simpa using q.1) (by simp)
    exact ⟨t,r.thenRun path,out⟩
  · have ne : xs ≠ [] := by simpa using h
    have r := hop v.start pc res.live
    have q := save_step b.save b.empty.pc w a xs.length res.ptr res.len (by omega)
    have keep :
        let u := after b.save saveBuffer (.zero b.empty.pc 22) w
        u.trap = false ∧ u.sp = s.sp ∧ u.ram = s.ram ∧ u.calls = w.calls := by
      rw [zero_pc];exact ⟨res.live,res.sp,res.ram,rfl⟩
    generalize after _ _ _ _ = u at r q keep
    obtain ⟨pu,au,tu,su,nu⟩ := q
    rw [if_neg h,v.initPC] at pu
    obtain ⟨lu,sp,ram,log⟩ := keep
    let y := withPC (initEdges.foldl applyOp u) b.init.endPC
    have init : Runs p u y := ⟨_,Piece.exec v.init pu lu⟩
    have lim : xs.length*3 < M := by omega
    obtain ⟨ay,ty,ny,addr,sy,iy⟩ := init_step b.init u a xs.length (s.get 0) au nu
      (su.trans res.src) (by omega) ptr (by omega)
    have inputs : Slice y (s.get 0) xs := by
      have mem : y.ram = s.ram := ram
      exact ⟨data.aligned,data.bound,fun i => by
        simpa only [row,read32,S.read,mem] using data.cells i⟩
    have total : y.get 20 = xs.length*3 := ty.trans (tu.trans res.total)
    obtain ⟨z,path,k,loc,m,_,last,_⟩ := buildEdges p b.loop v.loop y v.checkPC lu
      0 a (s.get 0) xs ne iy addr ny (by simpa using sy) (by simpa using total)
      (total.symm ▸ lim) inputs cap storage.aligned storage.source
    have mem : y.ram = s.ram := ram
    rw [mem] at m
    obtain ⟨t,rt,out⟩ := finish b p v s z a xs k.live (k.sp.trans sp)
      (k.calls.trans (log.trans res.calls)) ((k.regs 19 (by decide)).trans ay)
      m cap (by rw [if_neg ne,loc,v.fullPC]) (fun _ => last.trans total)
    exact ⟨t,((r.thenRun init).thenRun path).thenRun rt,out⟩

/-- At the allocator boundary the source and frame are already established.
    A null result needs no output allocation or separation assumptions. -/
theorem edges_outcome (img : Image) (e : Env) (b : Builder)
    (v : b.Valid (program img e) img.malloc) (missing : fetch img img.malloc = none)
    (s : S) (pc : s.pc = b.site.call.pc) (live : s.trap = false)
    (xs : List Triangle) (count : s.get 1 = xs.length) (ptr : s.get 0 < M)
    (data : Slice s (s.get 0) xs) (cap : xs.length*24 < M) (small : e.tmp < M)
    (storage : e.tmp ≠ 0 → Storage s e.tmp xs.length) :
    ∃ t, Runs (program img e) s t ∧
      if e.tmp = 0 then
        Halt b.fault s t (.malloc (bytes xs.length)::s.calls) ∧ step (program img e) t = none
      else Transfer b s t e.tmp xs := by
  obtain ⟨w,path,loc,res⟩ := reserve img e _ s v.alloc missing pc live _ count ptr cap small
  by_cases z : e.tmp = 0
  · have stop := null_exit v.alloc v.stop v.fail w loc res.live (res.ptr.trans z)
    refine ⟨_,path.thenRun ⟨_,stop⟩,?_⟩
    rw [if_pos z]
    exact ⟨⟨rfl,rfl,res.sp,res.ram,res.calls⟩,rfl⟩
  · have ok := Pass.checked _ _ _ _ v.alloc w loc res.live (by rw [res.ptr];exact z)
    let u := withPC w b.site.check.next
    have ru : Reserved s u xs.length e.tmp :=
      ⟨res.live,res.sp,res.ram,res.calls,res.ptr,res.src,res.len,res.total⟩
    obtain ⟨t,run,h⟩ := construct b _ v s u _ xs v.next ru ptr data (storage z)
    exact ⟨t,(path.thenRun ⟨_,ok⟩).thenRun run,by rw [if_neg z];exact h⟩

end A64.ISA.Mesh
