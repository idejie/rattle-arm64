import A64MeshEdges
namespace A64.ISA.Mesh
open Closure

def reach (p : Program) (stop : S → Bool) : Nat → S → Option S
  | 0, _ => none
  | fuel+1, s => if stop s then some s else (step p s).bind (reach p stop fuel)

/-- Perturb every non-padding word, including all loop back edges and calls.
    Recheck the decoded block against the same certificate. -/
def mutations (img : Image) (b : Builder) (r : RangeCode) : IO Unit := do
  let sites : List (Piece × List Op) := [
    (r.head,[.zero r.good 12]),(r.first,[.test r.bad 2]),(r.second,[.test r.bad 2]),
    (r.third,[.test r.head.pc 3]),(b.site.call,[.branch img.malloc true]),
    (b.site.check,[.zero b.fault.pc 0]),(b.save,[.zero b.empty.pc 22]),(b.init,[]),
    (b.loop.check,[.test b.fault.pc 2]),(b.loop.ab,[.test b.fault.pc 2]),
    (b.loop.bc,[.test b.fault.pc 2]),(b.loop.ca,[.nonzero b.loop.check.pc 8]),
    (b.full,[.branch b.sort true]),(b.empty,[.branch b.sort true])]
  let mut count := 0
  for (part,last) in sites do
    let expected := part.body ++ last
    unless block (program img ⟨0,0,fun _ => 0⟩) expected.length part.pc == some expected do
      throw <| IO.userError "invalid mesh witness"
    for (op,j) in expected.zipIdx do
      if op == .nop then continue
      let k := (part.pc-img.start)/4+j
      let mask := match op with
        | .orShift .. | .addImm .. | .load32 .. | .literal .. => 1024
        | _ => 32
      let bad := {img with words := img.words.setIfInBounds k (img.words[k]! ^^^ mask)}
      if block (program bad ⟨0,0,fun _ => 0⟩) expected.length part.pc == some expected then
        throw <| IO.userError s!"accepted modified mesh instruction at {part.pc+j*4}"
      count := count+1
  IO.println s!"rejected {count} mesh prefix mutations"

/-- These small fixtures exercise all three early exits, both sort calls and
    a null allocation. The proof above uses no execution budget. -/
def replayPrefix (img : Image) (b : Builder) (r : RangeCode) : IO Unit := do
  let mut count := 0
  for ptr in [0x100000,0x100004] do
    for n in [0,1,2,7] do
      for invalid in (if n == 0 then [3] else [0,1,2,3]) do
        for a in [0,0x200000] do
          let e : Env := ⟨a,0,fun i => M-1-i⟩
          let mut s : S := {pc := img.start,sp := 0x800000,calls := [.free 17]}
          s := ((s.put 0 ptr).put 1 n).put 2 (2^48+100)
          s := (s.write (0x200000-8) 123).write (0x200000+24*n) 456
          let mut keys := #[]
          for i in [:n] do
            let vs := (List.range 3).map fun j => if i+1 == n && j == invalid then 100 else i*3+j+1
            for j in [:3] do
              let addr := ptr+i*12+j*4
              let word := addr/8*8
              s := s.write word (s.read word + vs[j]! * 2^(8*(addr%8)))
              keys := keys.push (vs[j]! * 2^32 + vs[(j+1)%3]!)
          let some t := reach (program img e) (fun t => t.trap || t.pc == b.sort || t.pc == r.bad)
              2048 s | throw <| IO.userError "mesh execution failed"
          unless t.sp+48 == s.sp && t.read (0x200000-8) == 123 && t.read (0x200000+24*n) == 456 do
            throw <| IO.userError "mesh guard corrupted"
          for j in [:n*3] do
            unless t.word32 (ptr+4*j) == s.word32 (ptr+4*j) do
              throw <| IO.userError "changed triangle"
          if invalid < 3 then
            unless !t.trap && t.pc == r.bad && t.calls == s.calls do
              throw <| IO.userError "missed range error"
          else
            unless t.calls == .malloc (max 1 (24*n)) :: s.calls do
              throw <| IO.userError "invalid edge allocation"
            if a == 0 then
              unless t.trap && t.pc == b.fault.endPC do throw <| IO.userError "missing edge trap"
            else
              unless !t.trap && t.pc == b.sort && t.get 0 == a && t.get 1 == n*3 &&
                  t.get 30 == (if n == 0 then b.empty.next else b.full.next) &&
                  Data.array t.read a (3*n) == keys.toList do
                throw <| IO.userError "invalid edge array or sort arguments"
          count := count+1
  IO.println s!"{count} mesh prefix paths passed"
  mutations img b r
end A64.ISA.Mesh
