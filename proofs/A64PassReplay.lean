import A64Refinement

namespace A64.ISA

/-- Follow each physical instruction so the predicted cost is tested
    independently of the interpreter's block size. -/
def replaySteps (p : Program) (s : S) (cost : Nat) : IO S := do
  let mut u := s
  for _ in [:cost] do
    let some t := step p u | throw <| IO.userError s!"bad instruction at {u.pc}"
    u := t
  return u

def Mask.replay (p : Program) (r : Mask.Code) : IO Unit := do
  let base := 0x100000
  for n in [1:32] do
    let k := n/8
    let xs := (List.range n).map fun i => (2^63 ||| ((i*0x3939ac56b47d85)%2^63))
    let mut s : S := {pc := if k = 0 then r.setup.pc else r.wide.pc, sp := 0x800000}
    for (x,i) in xs.zipIdx do s := s.write (base+i*8) x
    for j in [:8] do
      let q := Data.seed j
      s := s.vput j (q.1.toNat,q.2.toNat)
    s := (((s.put 19 base).put 22 n).put 8 (k*8)).put 9 (base+32)
    s := ((s.put 10 (k*8)).put 21 0).put 23 (M-1)
    let cost := if k = 0 then r.setup.body.length+n*(r.tail.body.length+1) else r.cost k (n%8)
    let t ← replaySteps p s cost
    unless t.pc == r.tail.next && !t.trap && Mask.acc t == Radix.measure xs &&
        t.get 19 == base && t.get 22 == n && Data.array t.read base n == xs do
      throw <| IO.userError s!"mask mismatch at length {n}"
  IO.println "31 mask paths passed"

def Pass.replay (img : Image) (routes : List Pass.Route)
    (bridges : List (Pass.Route × Pass.Route × Pass.Bridge)) : IO Unit := do
  let p := program img ⟨0,0,fun i => M-1-i⟩
  let mut transitions := 0
  unless routes.length == 8 do throw <| IO.userError "incomplete pass table"
  for r in routes do
    let stage := r.count.stage
    let src := 0x100000
    let dst := 0x200000
    let hist := 0x300000
    let bins := if stage < 6 then 2048 else 4
    let unit := if stage = 6 then 1 else if stage = 7 then 2^32 else 2^(11*stage)
    for n in [1,2,3,4,5,6,30,31,32,33,34,35] do
      let tag := if stage = 0 then 2^22 else 4
      let nextUnit := if stage = 6 then 2^32 else if stage = 7 ∨ stage = 5 then 0 else unit*2048
      let xs := (List.range n).map fun i => (i%3)*unit + (i/3%3)*nextUnit + (n-i)*tag
      let key := fun x : Nat => x/unit%bins
      let sorted := [0,1,2].flatMap fun j => xs.filter fun x => key x == j
      let width := r.count.n
      let rem := n%width
      let mut s : S := {pc := r.count.pc, sp := 0x800000}
      s := (((s.put (Pass.srcReg stage) src).put (Scatter.dest stage) dst).put 21 hist).put 22 n
      s := (((s.put 23 (3+3*2^32)).put 26 3).put 25 ((bins-1)*8)).put (Pass.lenReg stage) (n-1)
      s := (((s.put 8 rem).put 9 (if rem = 0 then width else rem)).put 10 0).put 11 (src+Count.bias width)
      s := s.put 12 (M-(n-rem))
      if n < width then
        s := {s.put 9 src with pc := r.rest.pc}
      for (x,i) in xs.zipIdx do s := s.write (src+8*i) x
      let guards := [src-8,src+8*n,hist-8,hist+8*bins,dst-8,dst+8*n]
      for a in guards do s := s.write a 12345
      let u ← replaySteps p s (r.cost (n/width) bins n)
      unless u.pc == r.endPC n && !u.trap && Data.array u.read src n == xs &&
          Data.array u.read dst n == sorted && guards.all (fun a => u.read a == 12345) &&
          (List.range' 18 13).all (fun i => u.get i == s.get i) &&
          (List.range bins).all (fun j => u.read (hist+8*j) == (xs.filter fun x => key x ≤ j).length) do
        throw <| IO.userError s!"pass mismatch at stage {stage}, length {n}, PC {u.pc} expected {r.endPC n}"
      for (prev,next,b) in bridges do
        if prev.count.stage != stage then continue
        let t ← replaySteps p u (b.cost next n)
        let j := n/next.count.n
        unless t.pc == (if j == 0 then next.rest.pc else next.count.pc) &&
            (List.range bins).all (fun i => t.read (hist+i*8) == 0) &&
            (List.range' 18 12).all (fun i => t.get i == s.get i) &&
            t.get (Pass.srcReg next.count.stage) == dst && t.get (Scatter.dest next.store.stage) == src &&
            Data.array t.read dst n == sorted && Data.array t.read src n == xs do
          throw <| IO.userError s!"reset mismatch after stage {stage} at length {n}"
        let last ← replaySteps p t (next.cost j bins n)
        let key2 := fun x : Nat => x/nextUnit%bins
        let ordered := [0,1,2].flatMap fun a => sorted.filter fun x => key2 x == a
        unless last.pc == next.endPC n && !last.trap && Data.array last.read src n == ordered &&
            Data.array last.read dst n == sorted && guards.all (fun a => last.read a == 12345) do
          throw <| IO.userError s!"second pass mismatch after stage {stage} at length {n}"
        transitions := transitions+1
  unless transitions == 72 do throw <| IO.userError "incomplete bridge coverage"
  IO.println "72 inter-pass paths passed"
  IO.println "96 composed pass paths passed"

def Pass.Loops.replay (img : Image) (g : Pass.Loops) : IO Unit := do
  let base := 0x100000
  let p := program img ⟨0x200000,0x300000,fun i => M-1-i⟩
  for n in [2,3,4,5,6,7,8,9,15,16,30,31] do
    for compact in [true,false] do
      let xs := (List.range n).map fun i =>
        if compact then 2^63+(i%2)*(2^32+1) else if i%2 = 0 then M-1 else i*12345
      let k := n/8
      let mut s : S := {pc := if k = 0 then g.mask.setup.pc else g.mask.wide.pc, sp := 0x800000}
      let guards := [base-8,base+n*8,0x200000-8,0x200000+n*8,0x300000-8,
                     0x300000+(if compact then 2 else 2048)*8]
      for a in guards do s := s.write a 12345
      for i in [:2] do s := s.write (0x300000+i*8) 99
      for (x,i) in xs.zipIdx do s := s.write (base+i*8) x
      for j in [:8] do
        let q := Data.seed j
        s := s.vput j (q.1.toNat,q.2.toNat)
      s := (((s.put 19 base).put 22 n).put 8 (k*8)).put 9 (base+32)
      s := ((s.put 10 (k*8)).put 21 0).put 23 (M-1)
      let t ← replaySteps p s (g.steps xs)
      unless Radix.dense xs == compact && t.pc == g.exit xs && !t.trap &&
          Data.array t.read base n == xs.mergeSort && guards.all (fun a => t.read a == 12345) do
        throw <| IO.userError s!"schedule mismatch at length {n}, compact={compact}"
  IO.println "24 full loop schedules passed"

/-- Reject a changed operand in every non-loop boundary block. A block
    consisting only of padding and a branch mutates the branch offset. -/
def Body.boundaries (img : Image) (b : Body) : IO Unit := do
  let sites : List (Nat × List Op) := [
    (b.route.entry,b.route.first ++ [.test b.route.target 2]),
    (b.route.resume,b.route.last ++ [.ret 30]),
    (b.init.select.pc,b.init.select.body ++ [.test b.init.wide.pc 2]),
    (b.init.small.pc,b.init.small.body ++ [.branch b.loops.mask.setup.pc false]),
    (b.init.wide.pc,b.init.wide.body),
    (b.release.jump.pc,b.release.jump.body ++ [.branch b.release.hist.pc false]),
    (b.release.hist.pc,b.release.hist.body ++ [.branch img.free true]),
    (b.release.tmp.pc,b.release.tmp.body),
    (b.tail.pc,b.tail.body ++ [.branch img.free false])]
  for (pc,expected) in sites do
    let p := program img ⟨0,0,fun _ => 0⟩
    unless block p expected.length pc == some expected do
      throw <| IO.userError s!"invalid boundary witness at {pc}"
    let some i := (List.range expected.length).find? (fun j => expected[j]? != some .nop)
      | throw <| IO.userError s!"empty boundary at {pc}"
    let index := (pc-img.start)/4+i
    let bad := {img with words := img.words.setIfInBounds index (img.words[index]! ^^^ 1)}
    if block (program bad ⟨0,0,fun _ => 0⟩) expected.length pc == some expected then
      throw <| IO.userError s!"accepted changed boundary word at {pc+4*i}"
  IO.println s!"rejected {sites.length} boundary mutations"

/-- Start at the actual function symbol with dirty vectors, a previous
    call log and nonzero frame guards. Spend exactly the proven cost. -/
def Body.replay (img : Image) (b : Body) : IO Unit := do
  Body.boundaries img b
  let e : Env := ⟨0x210000,0x310000,fun j => M-1-j⟩
  let p := program img e
  let base := 0x110000
  let mut checked := 0
  for n in [0,1,2,5,6,7,8,9,15,16,30,31] do
    for compact in [true,false] do
      if n < 2 && !compact then continue
      let xs := (List.range n).map fun i =>
        if compact then 2^63 + ((n-i)%2)*(2^32+1) else (n-i)*0x1939ac56b47d85 % M
      let mut s : S := {pc := img.start,sp := 0x810000,calls := [.free 0x910000]}
      for i in [:31] do s := (s.put i (M-42-i)).vput i (i+1,i+2)
      s := ((s.put 0 base).put 1 n).put 30 0x990000
      for (x,i) in xs.zipIdx do s := s.write (base+8*i) x
      let guards := [s.sp-88,s.sp,base-8,base+8*n,e.tmp-8,e.tmp+8*n,
                     e.hist-8,e.hist+8*Pass.numBins xs]
      for a in guards do s := s.write a 113
      let t ← replaySteps p s (b.cost xs)
      unless !t.trap && t.pc == s.get 30 && t.sp == s.sp &&
          (List.range' 19 11).all (fun i => t.get i == s.get i) &&
          t.calls == (history e xs).reverse ++ s.calls &&
          (n < 2 || Radix.dense xs == compact) &&
          Data.array t.read base n == xs.mergeSort && guards.all (fun a => t.read a == 113) do
        throw <| IO.userError s!"function mismatch at length {n}, compact={compact}"
      checked := checked+1
  IO.println s!"{checked} entry-to-caller paths passed"
end A64.ISA
