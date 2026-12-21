"""Export physical code in address order, independently of recovered loop order."""
from arm_cfg import Image, sorting, require


def machine(path):
    image = Image(path)
    view = sorting(image)
    start = image.symbols['_sort']
    stop = max(view.physical.values())+4
    stubs = {}
    for pc in view.physical.values():
        op, arg = image.ins[pc]
        if op in ('bl', 'b') and 'symbol stub for:' in arg:
            addr, name = int(arg.split()[0], 16), arg.split()[-1]
            require(stubs.setdefault(name, addr) == addr, 'inconsistent dynamic stub')
    names = ('_malloc', '_calloc', '_bzero', '_free')
    require(set(stubs) == set(names) and len(set(stubs.values())) == 4, 'unsupported bindings')
    require(all(not start <= pc < stop for pc in stubs.values()), 'stub overlaps text')
    code = [image.words[pc] for pc in range(start, stop, 4)]
    return start, code, [stubs[name] for name in names]


def declaration(info):
    start, code, stubs = info
    rows = [', '.join(map(hex, code[i:i+12])) for i in range(0, len(code), 12)]
    text = ',\n    '.join(rows)
    return f"""def image : A64.ISA.Image :=
  ⟨{start:#x}, #[{text}],
   {', '.join(map(hex, stubs))}⟩
"""


def ops(row, expected):
    body = []
    i = 0
    for word in row:
        if word == 0xd503201f:
            body.append('.nop')
        else:
            body.append(f'{expected}[{i}]')
            i += 1
    return '['+', '.join(body)+']'


def scan_routes(info):
    start, code, _ = info
    routes = []
    for end, w in enumerate(code):
        if w & 0xff00001f != 0x54000001:
            continue
        imm = (w >> 5) & 0x7ffff
        begin = end + imm - 0x80000
        if not 0 <= begin < end:
            continue
        body = code[begin:end]
        first = next((x for x in body if x != 0xd503201f), None)
        if first not in (0xf8686aaa, 0xf8686aab):
            continue
        dense = str(first == 0xf8686aab).lower()
        instructions = ops(body, f'(scanOps {dense})')
        routes.append(f'⟨{start+4*begin:#x}, {dense}, {instructions}⟩')
    require(len(routes) == 8, 'expected eight linked histogram scans')
    return 'def scans : List ScanRoute := [' + ',\n    '.join(routes) + """]

theorem scans_valid : ∀ r ∈ scans, ScanRoute.Valid bare r := by
  intro r h
  simp only [scans,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h <;> subst r <;> unfold ScanRoute.Valid <;>
    exact ⟨by decide,by decide,by decide⟩

theorem scan_result (r : ScanRoute) (linked : r ∈ scans) (e : Env)
    (base bins : Nat) (h : Radix.Buffer) (large : base+bins*8 < A64.M)
    (mode : r.dense = false → bins = 2048)
    (limit : ∀ i, i ≤ bins → Radix.scan h i < A64.M)
    (s : S) (inv : ScanState r base bins 0 h s) :
    ∃ t, steps (program image e) (bins*(r.body.length+1)) s = some t ∧ t.pc = r.exitPC ∧
      t.trap = false ∧ ∀ i, i < bins → t.read (base+i*8) = Radix.scan h i := by
  have cert := scans_valid r linked
  unfold ScanRoute.Valid at cert
  rw [block_ext bare (program image e) rfl] at cert
  exact scan_refines _ r cert base bins h large mode limit s inv

#print axioms scan_result
"""


def short_route(info):
    start, code, _ = info
    split = next(i for i, w in enumerate(code) if w & 0xff00001f == 0x54000002)
    ret = code.index(0xd65f03c0, split+1)
    imm = (code[split] >> 5) & 0x7ffff
    target = start+4*(split+(imm if imm < 0x40000 else imm-0x80000))

    first, last = ops(code[:split], 'saveOps'), ops(code[split+1:ret], 'restoreOps')
    after = len(code) - code[::-1].index(0xaa1403e0)
    end = next(i for i in range(after, len(code)) if code[i] >> 26 == 5)
    tail = ops(code[after:end], 'restoreOps')
    return f"""set_option maxRecDepth 16384
set_option maxHeartbeats 6000000
open A64.ISA
def route : Route := ⟨image.start, {first}, {target:#x}, {last}⟩

def tailRoute : Tail := ⟨{start+4*after:#x}, {tail}⟩

theorem tail_valid : tailRoute.Valid image := by
  unfold Tail.Valid
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

def bare : Program := ⟨fetch image, fun _ => none⟩

theorem route_valid : route.Valid bare := by
  unfold Route.Valid
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
"""


def count_routes(parts):
    """Use the same trace and data witnesses as the structured phase proofs."""
    definitions, names = [], []
    for stage in range(8):
        phase = f'count{stage}.code'
        for j, kind in enumerate(('bulk', 'tail')):
            row = parts[6+5*stage+j]
            name = f'physical{stage}_{kind}'
            names.append(name)
            width = f'{phase}.size' if j == 0 else '1'
            body = f'({phase}.{kind}.map (Count.lower {width}) ++ Count.latchOps {width})'
            physical = ops([word for _, word in row[:-1]], 'body')
            definitions.append(f"""def {name} : Count.Route :=
  let body := {body}
  ⟨{row[0][0]:#x}, {width}, {stage}, {phase}.{kind}, {physical}⟩

theorem {name}_ok : Count.Route.Valid bare {name} := by
  unfold Count.Route.Valid
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_, ?_⟩
  · intro src mask buffers initial; rfl
  · intro src mask frame; rfl
""")
    cases = '|'.join(['h'] * len(names))
    branches = '\n'.join(f'  · exact {n}_ok' for n in names)
    return '\n'.join(definitions) + f"""
def counts : List Count.Route := [{', '.join(names)}]

theorem counts_valid : ∀ r ∈ counts, Count.Route.Valid bare r := by
  intro r h
  simp only [counts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with {cases} <;> subst r
{branches}

theorem counts_fit : ∀ r ∈ counts, Count.Route.Fits image r := by
  intro r h
  simp only [counts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with {cases} <;> subst r <;> unfold Count.Route.Fits <;>
    exact ⟨by decide, by decide⟩

theorem count_result (r : Count.Route) (linked : r ∈ counts) (e : Env)
    (l : Count.Layout) (m : BitVec 64) (xs : List Nat) (h : Radix.Buffer) (s : S)
    (input : Count.Input r l m xs) (cursor : Count.Cursor r l m s)
    (view : Count.View l (source xs) h s.ram) (bounded : Count.Bounded r s)
    (k : Nat) (size : l.len = r.n*k)
    (safe : ∀ j, h j + Radix.count (digit r.stage m) xs j < A64.M) :
    k*(r.ops.length+1) < sortBudget image l.len ∧
    ∃ t, run (program image e) r.exitPC (sortBudget image l.len) s = some t ∧
      steps (program image e) (k*(r.ops.length+1)) s = some t ∧
      t.pc = r.exitPC ∧ t.trap = false ∧
      (∀ i, i < l.bins → t.ram.get (l.hist+i*8) = h i + Radix.count (digit r.stage m) xs i) ∧
      ∀ a, a < l.hist ∨ l.hist+l.bins*8 ≤ a → t.ram.get a = l.original.get a := by
  have cert := counts_valid r linked
  unfold Count.Route.Valid at cert
  rw [block_ext bare (program image e) rfl] at cert
  exact Count.budget_result image e r cert (counts_fit r linked) l m xs h s input
    cursor view bounded k size safe

theorem execution_bound (e : Env) (s t : S)
    (ok : run (program image e) (s.get 30) (sortBudget image (s.get 1)) s = some t) :
    ∃ k, k ≤ 64*(sortBudget image (s.get 1)-1) ∧ steps (program image e) k s = some t :=
  run_bound _ _ _ _ _ ok

#print axioms A64.ISA.scheduled_execution
#print axioms A64.ISA.inspect_eq
#print axioms A64.ISA.run_mono
#print axioms execution_bound
#print axioms count_result
"""


def step_proofs(info, parts):
    return declaration(info) + short_route(info) + scan_routes(info) + count_routes(parts) + """
theorem short_result (s : S)
    (start : s.pc = image.start) (live : s.trap = false) (short : s.get 1 < 2)
    (space : 80 ≤ s.sp) (small : s.sp < A64.M) (bounded : ∀ i, s.get i < A64.M)
    (safe : s.get 0 + s.get 1*8 ≤ A64.M)
    (sep : apart (s.sp-80) 10 (s.get 0) (s.get 1)) (scratch : Nat → Radix.Buffer) :
    ∃ t, steps bare ((route.first.length+1)+(route.last.length+1)) s = some t ∧
      t.trap = false ∧ t.pc = s.get 30 ∧ t.sp = s.sp ∧
      (∀ j, t.get j = s.get j) ∧ t.calls = s.calls ∧
      array t.read (s.get 0) (s.get 1) = Radix.runtimeSort (input (project s)) scratch :=
  short_return bare route route_valid s start live short space small bounded safe sep scratch

theorem validated_result (e : Env) (fuel : Nat) (s : S)
    (start : s.pc = image.start) (pre : Normal kernel (project s) e.tmp e.hist)
    (ok : validate (program image e) kernel e fuel {s with pc := image.start} = true)
    (scratch : Nat → Radix.Buffer) :
    ∃ n t, steps (program image e) n s = some t ∧ t.trap = false ∧
      t.pc = s.get 30 ∧ t.sp = s.sp ∧ (∀ j, 19 ≤ j → j ≤ 29 → t.get j = s.get j) ∧
      array t.read (s.get 0) (s.get 1) = Radix.runtimeSort (input (project s)) scratch ∧
      protocol (layout (project s) e.tmp e.hist (plan kernel (input (project s)))) .empty
        t.calls.reverse = true := by
  rw [← start] at ok
  exact validate_sound _ _ _ _ s ⟨vector_ok, ready⟩ pre ok scratch

theorem checked_simulation (e : Env) (s : S) (fuel : Nat)
    (start : s.pc = image.start) (pre : Normal kernel (project s) e.tmp e.hist)
    (ok : compareRun image e fuel {s with pc := image.start} = true)
    (scratch : Nat → Radix.Buffer) :
    ∃ n t r, steps (program image e) n s = some t ∧
      executeSort kernel (project s) e.tmp e.hist e.volatile = .returned r ∧
      t.trap = false ∧ t.pc = r.pc ∧ t.sp = r.cpu.sp ∧
      (∀ j, 19 ≤ j → j ≤ 29 → t.get j = r.cpu.reg j) ∧
      array t.read (s.get 0) (s.get 1) = array r.cpu.mem (s.get 0) (s.get 1) ∧
      array t.read (s.get 0) (s.get 1) = Radix.runtimeSort (input (project s)) scratch := by
  rw [← start] at ok
  exact forward_checked _ _ _ s _ ⟨vector_ok, ready⟩ pre ok scratch

theorem tail_result (e : Env)
    (s : S) (live : s.trap = false) :
    ∃ t, steps (program image e) (tailRoute.body.length+1+1) (withPC s tailRoute.pc) = some t ∧
      t.pc = (pop s).get 30 ∧ t.sp = (pop s).sp ∧ t.ram = (pop s).ram ∧
      t.trap = false ∧ t.calls = A64.Data.Call.free ((pop s).get 0) :: (pop s).calls ∧
      ∀ j, 19 ≤ j → j ≤ 29 → t.get j = (pop s).get j :=
  tail_return image e tailRoute tail_valid s live

#print axioms tail_result
#print axioms checked_simulation
#print axioms short_result
#print axioms validated_result
"""


def checks():
    return """
open Linked A64.ISA

def initial (xs : List Nat) : S :=
  let s : S := {pc := image.start, sp := 0x800000}
  let s := ((s.put 0 0x100000).put 1 xs.length).put 30 0x900000
  let s := (List.range' 19 11).foldl (fun t i => t.put i (i*131)) s
  xs.zipIdx.foldl (fun t p => t.write (0x100000+p.2*8) p.1) s

def env : Env := ⟨0x200000,0x300000, fun i => 0x1234+i⟩

def checkRun (xs : List Nat) : IO Unit := do
  let s := initial xs
  let prog := program image env
  let fuel := sortBudget image xs.length
  unless compareRun image env fuel s do
    let reason := match inspect prog (s.get 30) fuel s with
      | .exhausted pc => s!"budget exhausted at {pc}"
      | .invalid pc => s!"invalid instruction or fetch at {pc}"
      | .runtime pc => s!"runtime contract failed at {pc}"
      | .done t => if t.trap then s!"trap at {t.pc}" else "output or ABI mismatch"
    throw <| IO.userError s!"{xs.length} keys, {reason}"
  if xs.length < 10 then
    unless validate prog kernel env fuel s do
      throw <| IO.userError "structured outcome disagrees"
  IO.println s!"checked {xs.length} keys"

#eval checkRun []
#eval checkRun [7]
#eval checkRun [1,0]
#eval checkRun [2,0,1,1,2,0,2]
#eval checkRun [2,0,1,1,2,0,2,0]
#eval checkRun [1,0,0,1,0,0,1,1,0]
#eval checkRun [0xffffffffffffffff,1,0,2,0,0x8000000000000000,3,3,7,1,2,5,9]
"""


def regression(info):
    """Check the unmodified program, allocation traps, bad code and low fuel."""
    _, code, _ = info
    branch = next(i for i, w in enumerate(code) if w & 0xff00001f == 0x54000002)
    store = next(i for i, w in enumerate(code) if w & 0xffe0ffe0 == 0xf8207a80)
    return checks() + f"""
def reject (bad : Image) (xs : List Nat) : IO Unit := do
  if compareRun bad env (sortBudget bad xs.length) (initial xs) then throw <| IO.userError "accepted bad run"

def failure (e : Env) (xs : List Nat) : IO Unit := do
  let s := initial xs
  let some t := run (program image e) (s.get 30) (sortBudget image xs.length) s
    | throw <| IO.userError "no trap state"
  match A64.Data.executeSort kernel (project s) e.tmp e.hist e.volatile with
  | .trap calls =>
    unless t.trap && t.calls.reverse == calls do throw <| IO.userError "trap mismatch"
  | _ => throw <| IO.userError "expected failed allocation"

#eval do
  for pc in [image.start, image.free, 3] do
    if compareRun image env (sortBudget image 1) ((initial [7]).put 30 pc) then
      throw <| IO.userError "accepted invalid return address"
  let s := initial [1,0]
  let bad := {{image with words := image.words.setIfInBounds 0 0}}
  let .exhausted _ := inspect (program image env) (s.get 30) 1 s
    | throw <| IO.userError "missing exhaustion diagnostic"
  let .invalid _ := inspect (program bad env) (s.get 30) (sortBudget bad 2) s
    | throw <| IO.userError "missing invalid opcode diagnostic"
  let .runtime _ := inspect (program image env) (s.get 30) 2
    (withPC ((s.put 0 1).put 1 3) image.calloc)
    | throw <| IO.userError "missing runtime diagnostic"
  reject bad [1]
  reject {{image with words := image.words.setIfInBounds {branch} {code[branch]^1:#x}}} [1,0]
  reject {{image with words := image.words.setIfInBounds {store} {code[store]^2:#x}}}
    [0xffffffffffffffff,1,0,2,0,0x8000000000000000,3,3,7,1,2,5,9]
  for xs in [[1,0], [0xffffffff,1,2]] do
    failure {{env with tmp := 0}} xs
    failure {{env with hist := 0}} xs
  for r in counts do
    let ix := (r.pc - image.start) / 4 + r.ops.length
    let changed := image.words[ix]! ^^^ 32
    let mutant := {{image with words := image.words.setIfInBounds ix changed}}
    if block (program mutant env) (r.ops.length+1) r.pc == some (r.ops ++ [A64.ISA.Op.test r.pc 1]) then
      throw <| IO.userError "accepted a shifted count back edge"
  IO.println s!"rejected {{counts.length}} shifted count back edges"
  let large := 12000 :: List.replicate 12000 0
  let big := initial large
  let .exhausted _ := inspect (program image env) (big.get 30) 24000 big
    | throw <| IO.userError "expected the old fixed budget to exhaust"
  checkRun large
  IO.println "PC execution and fault checks passed"
"""
