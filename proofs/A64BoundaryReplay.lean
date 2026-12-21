import A64MeshEntry
import A64Outcome
import A64PassReplay

namespace A64.ISA

def replayFaults (img : Image) (b : Body) (fault : Piece) : IO Unit := do
  let mut count := 0
  for n in [0,1,2,3,7,8,9,16] do
    let xs := (List.range n).map fun i => if n%2 = 0 then i%2 else (i%2)*(M-1)
    for (tmp,hist) in [(0,0),(0,0x300000),(0x200000,0)] do
      let e : Env := ⟨tmp,hist,fun i => M-1-i⟩
      let p := program img e
      let mut s : S := {pc := img.start,sp := 0x800000,calls := [.free 1234]}
      s := ((s.put 0 0x100000).put 1 n).put 30 0x910000
      for (x,i) in xs.zipIdx do s := s.write (0x100000+i*8) x
      for a in [0,0x200000,0x300000,s.sp-88,s.sp] do s := s.write a 12345
      let t ← replaySteps p s (outcomeCost b fault e xs)
      unless Data.array t.read 0x100000 n == xs &&
          [0,0x200000,0x300000,s.sp-88,s.sp].all (fun a => t.read a == 12345) do
        throw <| IO.userError "failure modified input or guards"
      if n < 2 then
        unless !t.trap && t.pc == s.get 30 && t.sp == s.sp && t.calls == s.calls do
          throw <| IO.userError "short path allocated"
      else
        let log : List Data.Call := if tmp = 0 then [.malloc (8*n)]
          else [.calloc 1 (if n%2 = 0 then 16 else 16384),.malloc (8*n)]
        unless t.trap && t.pc == fault.endPC && t.sp+80 == s.sp &&
            t.calls == log ++ s.calls && (step p t).isNone do
          throw <| IO.userError s!"wrong allocation trap at {n} keys"
      count := count+1
  IO.println s!"{count} allocator paths passed"

def Mesh.replay (p : Program) (b : Mesh.Code) : IO Unit := do
  let mut count := 0
  for ptr in [0,0x100000,0x100004] do
    for n in [0,2,Mesh.limit,Mesh.limit+1] do
      let mut s : S := {pc := b.save.pc,sp := 0x800000}
      for i in [:31] do s := s.put i (41+i)
      s := ((s.put 0 ptr).put 1 n).put 2 (2^48+17)
      for i in [:4] do s := s.write (0x100000+i*8) (i*2+1+(i*2+2)*2^32)
      let t ← replaySteps p s (b.cost s)
      unless t.sp+48 == s.sp && t.calls == s.calls &&
          [0,8,16,24,32,40].map (fun i => t.read (t.sp+i)) == [63,62,61,60,70,71] do
        throw <| IO.userError "invalid mesh frame"
      if n > Mesh.limit || (ptr == 0 && n != 0) then
        unless t.trap && t.pc == b.fault.endPC && (step p t).isNone do
          throw <| IO.userError "missed invalid slice"
      else
        unless !t.trap && t.pc == b.setup.endPC && t.get 12 == n && t.get 9 == ptr &&
            t.get 8 == 12 && t.get 2 % 2^32 == 17 do
          throw <| IO.userError "incorrect range-loop entry"
        if n = 2 then
          for j in [:6] do
            unless Mesh.read32 t (ptr+4*j) == j+1+ptr%8/4 do
              throw <| IO.userError "incorrect packed u32 projection"
      count := count+1
  IO.println s!"{count} slice entry paths passed"
end A64.ISA
