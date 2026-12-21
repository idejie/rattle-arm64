import A64Scatter

namespace A64.ISA.Scatter

/-- Exercise a nonempty prefix and a pending suffix. The low tag is
    deliberately descending inside each bucket, so a comparison sort
    or an unstable reversal is observable. -/
def replay (img : Image) (r : Count.Route) (same : Bool) : IO Unit := do
  let src := 0x100000
  let dst := 0x200000
  let hist := 0x300000
  let guard := 0x123456789abcdef0
  let n := if r.n = 1 then 2 else 3*r.n
  let unit := if r.stage = 6 then 1 else if r.stage = 7 then 2^32 else 2^(11*r.stage)
  let tag := if r.stage = 0 then 4096 else 4
  let key := fun i => (if same then 1 else (i/2)%3)*unit + (n+2-i)*tag
  let all := (List.range (n+2)).map key
  let xs := (all.drop 1).take n
  let digitOf := fun x => x / unit % (if r.stage = 6 then 4 else 2048)
  let bucket := fun j => all.filter fun x => digitOf x == j
  let start := fun j => (all.filter fun x => digitOf x < j).length
  let mask := 3 + 3*2^32
  let mut s : S := {pc := r.pc, sp := 0x800000}
  s := (((s.put (dest r.stage) dst).put 21 hist).put 23 mask).put 26 3
  if r.n = 1 then
    s := (s.put 9 src).put 8 n
  else if r.n = 3 then
    s := ((s.put 12 (src+16)).put 9 0).put 11 n
  else
    s := ((s.put 11 (src+16)).put 10 0).put 12 (M-n)
  for (x,i) in xs.zipIdx do s := s.write (src+8*i) x
  let guards := [src-8,src+n*8,dst-8,dst+(n+2)*8,hist-8,hist+3*8]
  for a in guards do s := s.write a guard
  for j in [0,1,2] do
    s := s.write (hist+j*8) (start j + (digitOf (key 0) == j).toNat)
  s := s.write (dst+8*start (digitOf (key 0))) (key 0)
  let p := program img ⟨0,0,fun _ => 0⟩
  let some t := run p r.exitPC (sortBudget img n) s
    | throw <| IO.userError "scatter failed to terminate"
  let ordered := [0,1,2].flatMap bucket
  let want := ordered.map fun x => if x == key (n+1) then 0 else x
  unless !t.trap && t.pc == r.exitPC && Data.array t.read src n == xs &&
      Data.array t.read dst (n+2) == want && guards.all (fun a => t.read a == guard) &&
      [0,1,2].all (fun j => t.read (hist+j*8) ==
        start j + (bucket j).length - (digitOf (key (n+1)) == j).toNat) do
    throw <| IO.userError s!"scatter state mismatch at stage {r.stage}, width {r.n}, same={same}"

def replayAll (img : Image) (routes : List Count.Route) : IO Unit := do
  for r in routes do
    replay img r true
    replay img r false
  IO.println s!"{2*routes.length} stable scatter replays passed"
end A64.ISA.Scatter
