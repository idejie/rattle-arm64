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


def declaration(info, name='image'):
    start, code, stubs = info
    rows = [', '.join(map(hex, code[i:i+12])) for i in range(0, len(code), 12)]
    text = ',\n    '.join(rows)
    return f"""def {name} : A64.ISA.Image :=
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


def signed(value, bits):
    sign = 1 << (bits-1)
    return ((value & (2*sign-1)) ^ sign) - sign


class Fragments:
    """Read instruction ranges and resolve PC-relative branch immediates."""

    def __init__(self, info):
        self.start, self.words, self.stubs = info
        self.end = self.start + 4*len(self.words)

    def word(self, pc):
        require(self.start <= pc < self.end and (pc-self.start)%4 == 0,
                f'invalid instruction address {pc:#x}')
        return self.words[(pc-self.start)//4]

    def piece(self, begin, end, expected):
        require(self.start <= begin <= end <= self.end, 'invalid fragment range')
        code = [self.word(pc) for pc in range(begin, end, 4)]
        return f'⟨{begin:#x}, {ops(code, f"({expected})")}⟩'

    def target(self, pc):
        return pc + 4*signed(self.word(pc) >> 5, 19)

    def call_target(self, pc):
        return pc + 4*signed(self.word(pc), 26)


def mask_routes(info, parts):
    """Use the recovered back edges and the intervening physical words."""
    start, words, _ = info
    bulk, tail = parts[4:6]
    def piece(pc, body, name):
        return f'⟨{pc:#x}, {ops(body, "Mask."+name)}⟩'
    def loop(row, name):
        return piece(row[0][0], [w for _, w in row[:-1]], name)
    first = (bulk[-1][0]-start)//4+1
    last = (tail[0][0]-start)//4
    branch, = [i for i in range(first, last) if words[i] & 0xff00001f == 0x54000000]
    fold = piece(start+4*first, words[first:branch], 'foldOps')
    setup = piece(start+4*(branch+1), words[branch+1:last], 'tailOps')
    return f"""
def masks : Mask.Code :=
  ⟨{loop(bulk,'neon')},
   {fold},
   {setup},
   {loop(tail,'single')}⟩

theorem masks_valid : masks.Valid bare := by
  unfold Mask.Code.Valid Piece.Valid
  repeat' first | apply And.intro | decide

theorem mask_result (e : Env) (s : S) (xs ys : List Nat)
    (k : Nat) (size : xs.length = k*8) (view : Mask.Span s (s.get 19) (xs++ys))
    (live : s.trap = false) (pc : s.pc = if k = 0 then masks.fold.pc else masks.wide.pc)
    (init : reduce (Mask.lanes s) = Radix.measure []) (ptr : s.get 9 = (s.get 19+32)%A64.M)
    (len : s.get 10 = xs.length) (n : s.get 22 = xs.length+ys.length)
    (off : s.get 8 = xs.length) :
    ∃ t, steps (program image e) (masks.cost k ys.length) s = some t ∧ t.pc = masks.tail.next ∧
      t.trap = false ∧ Mask.Frame s t ∧ Mask.acc t = Radix.measure (xs++ys) := by
  have h := masks_valid
  unfold Mask.Code.Valid Piece.Valid at h
  simp only [block_ext bare (program image e) rfl] at h
  exact Mask.result _ masks h s xs ys k size view live pc init ptr len n off

#print axioms mask_result
"""


def scan_routes(info):
    start, code, _ = info
    routes = []
    for end, w in enumerate(code):
        if w & 0xff00001f != 0x54000001:
            continue
        begin = end + signed(w >> 5, 19)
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
    target = Fragments(info).target(start+4*split)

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


def physical_routes(parts, scatter):
    """Use the same trace and data witnesses as the structured phase proofs."""
    definitions, names = [], []
    role = 'scatter' if scatter else 'count'
    prefix = 'store' if scatter else 'physical'
    valid = 'Scatter.Valid' if scatter else 'Count.Route.Valid'
    fields = 'by decide, by decide, by decide, by decide, by decide'
    if not scatter:
        fields += ', by decide, by decide'
    checks = '  · intro src mask frame; rfl\n' * (2 if scatter else 1)
    for stage in range(8):
        phase = f'{role}{stage}.code'
        for j, kind in enumerate(('bulk', 'tail')):
            row = parts[6+5*stage+j+(3 if scatter else 0)]
            name = f'{prefix}{stage}_{kind}'
            names.append(name)
            width = f'{phase}.size' if j == 0 else '1'
            expand = f'Scatter.expand {stage}' if scatter else 'Count.lower'
            latch = 'Scatter.control' if scatter else 'Count.latchOps'
            body = f'({phase}.{kind}.map ({expand} {width}) ++ {latch} {width})'
            physical = ops([word for _, word in row[:-1]], 'body')
            definitions.append(f"""def {name} : Count.Route :=
  let body := {body}
  ⟨{row[0][0]:#x}, {width}, {stage}, {phase}.{kind}, {physical}⟩

theorem {name}_ok : {valid} bare {name} := by
  unfold {valid}
  refine ⟨{fields}, ?_, {"?_, ?_" if scatter else "?_"}⟩
  · intro src mask buffers initial; rfl
{checks}""")
    cases = '|'.join(['h'] * len(names))
    branches = '\n'.join(f'  · exact {n}_ok' for n in names)
    return '\n'.join(definitions) + f"""
def {role}s : List Count.Route := [{', '.join(names)}]

theorem {role}s_valid : ∀ r ∈ {role}s, {valid} bare r := by
  intro r h
  simp only [{role}s,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with {cases} <;> subst r
{branches}

theorem {role}s_fit : ∀ r ∈ {role}s, Count.Route.Fits image r := by
  intro r h
  simp only [{role}s,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with {cases} <;> subst r <;> unfold Count.Route.Fits <;>
    exact ⟨by decide, by decide⟩

"""


def count_routes(parts):
    return physical_routes(parts, False) + """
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


def scatter_routes(parts):
    return physical_routes(parts, True) + """
theorem scatter_result (r : Count.Route) (linked : r ∈ scatters) (e : Env)
    (l : Count.Layout) (z : Scatter.Target l) (m : BitVec 64)
    (all seen xs later : List Nat) (b : Buffers) (s : S)
    (input : Count.Input r l m xs) (cursor : Scatter.Cursor r z m s)
    (view : Scatter.Memory z xs b s) (bounded : Count.Bounded r s)
    (k : Nat) (size : l.len = r.n*k) (len : all.length = z.len)
    (pre : Scatter.Prefix (digit r.stage m) all seen xs later b) :
    Radix.WritesInBounds (digit r.stage m) z.len xs b.1 ∧
    k*(r.ops.length+1) < sortBudget image l.len ∧
    ∃ t, run (program image e) r.exitPC (sortBudget image l.len) s = some t ∧
      steps (program image e) (k*(r.ops.length+1)) s = some t ∧
      t.pc = r.exitPC ∧ t.trap = false ∧
      Scatter.Final z (digit r.stage m) all seen xs b t := by
  have cert := scatters_valid r linked
  unfold Scatter.Valid at cert
  rw [block_ext bare (program image e) rfl] at cert
  exact Scatter.result image e r cert (scatters_fit r linked) z m all seen xs later b s
    input cursor view bounded k size len pre

#print axioms scatter_result
"""


def pass_routes(info, parts):
    """Bind each internal transition to the adjacent physical loop witnesses."""
    image = Fragments(info)
    piece = image.piece

    def branch(begin, end, cc):
        pc, = [a for a in range(begin, end, 4)
               if image.word(a) & 0xff00001f == 0x54000000+cc]
        return pc

    def split(first, second, width, stage):
        begin, end = first[-1][0]+4, second[0][0]
        pc = branch(begin, end, 0)
        check = piece(begin, pc, f'Pass.testOps {width}')
        address = piece(pc+4, end, f'Pass.address {width} {stage}')
        skip = image.target(pc)
        return f'⟨{check}, {address}, {skip:#x}⟩'

    rows = []
    for i in range(8):
        a, b, c, d, e = parts[6+5*i:11+5*i]
        n, m = f'physical{i}_bulk.n', f'store{i}_bulk.n'
        init = piece(b[-1][0]+4, c[0][0], f'Pass.reset scans[{i}].dense')
        begin, end = c[-1][0]+4, d[0][0]
        pc = branch(begin, end, 3)
        skip = image.target(pc)
        short = piece(skip, branch(skip, e[0][0], 0), f'Pass.cmpOps {m}')
        dispatch = piece(begin, pc, f'Pass.dispatch {m} {i}')
        enter = piece(pc+4, end, f'Pass.enter {m} {i}')
        rows.append(f"""
def pass{i} : Pass.Route :=
  ⟨physical{i}_bulk, physical{i}_tail, {split(a,b,n,i)},
   ⟨{init}, scans[{i}]⟩, ⟨{dispatch}, {enter}, {skip:#x}⟩,
   store{i}_bulk, store{i}_tail, {split(d,e,m,i)}, {short}⟩

theorem pass{i}_valid : pass{i}.Valid bare := by
  refine ⟨physical{i}_bulk_ok, physical{i}_tail_ok, ?_, by decide, ?_, by decide, ?_,
    store{i}_bulk_ok, store{i}_tail_ok, ?_, by decide, by decide, by decide, ?_, by decide,
    by decide, by decide, by decide⟩
  all_goals
    simp only [Pass.Split.Valid,Pass.Link.Valid,Pass.Dispatch.Valid,ScanRoute.Valid,Piece.Valid]
    repeat' first | apply And.intro | decide
""")
    cases = '|'.join(['h']*8)
    branches = '\n'.join(f'  · exact pass{i}_valid' for i in range(8))
    return ''.join(rows) + f"""
def passes : List Pass.Route := [{', '.join(f'pass{i}' for i in range(8))}]
theorem passes_valid (e : Env) (r : Pass.Route) (linked : r ∈ passes) :
    r.Valid (program image e) := by
  apply Pass.transport (p := bare) (q := program image e) rfl
  simp only [passes,List.mem_cons,List.not_mem_nil,or_false] at linked
  rcases linked with {cases} <;> subst r
{branches}

theorem pass_result (e : Env) (r : Pass.Route) (linked : r ∈ passes)
    {{l : Count.Layout}} (z : Scatter.Target l) (m : BitVec 64) (xs : List Nat)
    (s : S) (k : Nat) (pre : Pass.Entry r z m xs s k) :
    let d := digit r.store.stage m
    ∃ t, steps (program image e) (r.cost k l.bins l.len) s = some t ∧
      t.pc = r.endPC l.len ∧ t.trap = false ∧ Pass.High s t ∧
      Scatter.Final z d xs [] xs (Pass.initialBuf z d xs) t :=
  Pass.result _ r (passes_valid e r linked) z m xs s k pre

#print axioms pass_result
#print axioms passes_valid
"""


def bridge_routes(info, parts):
    """Extract the six bzero calls and the dispatches they return to."""
    image = Fragments(info)
    piece = image.piece

    rows, names = [], []
    for i in range(7):
        prev, count, tail = parts[10+5*i:13+5*i]
        first, end = prev[-1][0]+4, count[0][0]
        calls = [a for a in range(first, end, 4) if image.word(a) >> 26 == 37 and
                 image.call_target(a) == image.stubs[2]]
        if not calls:
            continue
        call, = calls
        cond, = [a for a in range(call+4, end, 4) if image.word(a) & 0xff00001f == 0x54000003]
        skip = image.target(cond)
        branch, = [a for a in range(skip, tail[0][0], 4) if image.word(a) & 0xff00001f == 0x54000000]
        width = f'pass{i+1}.count.n'
        reset = piece(first, call, f'Pass.resetOps pass{i}.link.scan.dense')
        choose = piece(call+4, cond, f'Pass.countOps {width} {i+1}')
        setup = piece(cond+4, end, f'Pass.startOps {width} {i+1}')
        test = piece(skip, branch, f'Pass.cmpOps {width}')
        rows.append(f"""
def bridge{i} : Pass.Bridge := ⟨{reset}, ⟨{choose}, {setup}, {test}⟩⟩
theorem bridge{i}_valid : bridge{i}.Valid image pass{i} pass{i+1} := by
  simp only [Pass.Bridge.Valid,Pass.ClearCode,Pass.Head.Valid,Pass.Head.Body,Piece.Valid]
  repeat' first | apply And.intro | decide
""")
        names.append((f'pass{i}', f'pass{i+1}', f'bridge{i}'))
    require(len(names) == 6, 'expected six inter-pass histogram resets')
    table = ', '.join(f'({a},{b},{c})' for a, b, c in names)
    branches = '\n'.join(f'  · exact ⟨{a}_valid,{b}_valid,{c}_valid⟩' for a, b, c in names)
    return ''.join(rows) + f"""
def bridges : List (Pass.Route × Pass.Route × Pass.Bridge) := [{table}]

theorem bridges_valid (r next : Pass.Route) (b : Pass.Bridge) (h : (r,next,b) ∈ bridges) :
    r.Valid bare ∧ next.Valid bare ∧ b.Valid image r next := by
  simp only [bridges,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with {'|'.join(['⟨rfl,rfl,rfl⟩']*len(names))}
{branches}

theorem pair_result (e : Env) (r next : Pass.Route) (b : Pass.Bridge)
    (linked : (r,next,b) ∈ bridges) {{l : Count.Layout}} (z : Scatter.Target l)
    (m : BitVec 64) (xs : List Nat) (s : S) (k : Nat)
    (pre : Pass.Entry r z m xs s k) (maxBins : l.bins ≤ 65536)
    (fits : ∀ x ∈ xs, digit next.count.stage m x < l.bins) :
    let ys := Pass.values z (digit r.store.stage m) xs
    let d := digit next.store.stage m
    let j := l.len/next.count.n
    ∃ u t, steps (program image e) (r.cost k l.bins l.len+b.cost next l.len) s = some u ∧
      Pass.Entry next (Pass.flip z u.ram pre.same) m ys u j ∧
      steps (program image e) (r.cost k l.bins l.len+b.cost next l.len+next.cost j l.bins l.len)
        s = some t ∧ t.pc = next.endPC l.len ∧ t.trap = false ∧ Pass.SafeRegs s t ∧
      Scatter.Final (Pass.flip z u.ram pre.same) d ys [] ys
        (Pass.initialBuf (Pass.flip z u.ram pre.same) d ys) t := by
  obtain ⟨v,w,cert⟩ := bridges_valid r next b linked
  exact Pass.pair_result image e r next b
    (Pass.transport (p := bare) (q := program image e) rfl _ v)
    (Pass.transport (p := bare) (q := program image e) rfl _ w) cert z m xs s k pre maxBins fits

#print axioms pair_result
"""


def boot_routes(info, parts):
    """Recover the allocation paths from the mask fallthrough and call sites."""
    image = Fragments(info)
    piece = image.piece

    def find(pc, test):
        return next(a for a in range(pc, image.end, 4) if test(image.word(a)))

    def call(pc, name):
        bl = find(pc, lambda w: w >> 26 == 37)
        cbz = find(bl+4, lambda w: w >> 24 == 0xb4)
        return f"⟨{piece(pc,bl,name)}, {piece(bl+4,cbz,'[]')}, {image.target(cbz):#x}⟩", cbz+4

    tmp, select = call(parts[5][-1][0]+4, 'Pass.tmpOps')
    cond = find(select, lambda w: w & 0xff00001f == 0x54000003)
    choose = piece(select, cond, 'Pass.maskOps ++ Pass.chooseOps')
    setups = []
    for mode, stage, pc, reg in [('false', 0, cond+4, 23), ('true', 6, image.target(cond), 24)]:
        alloc, after = call(pc, f'Pass.histOps {mode}')
        pred = find(after, lambda w: w & 0xfffffc00 == 0xd1000400)
        fix = piece(after, pred+4, f'Pass.fixOps {mode}')
        branch = find(pred+4, lambda w: w & 0xff00001f == 0x54000003)
        skip = image.target(branch)
        cmp = find(skip, lambda w: w & 0xff00001f == 0x54000000)
        head = piece(pred+4, branch, f'Pass.firstOps {reg}')
        enter = piece(branch+4, parts[6+5*stage][0][0], f'Pass.startOps 6 {stage}')
        test = piece(skip, cmp, 'Pass.cmpOps 6')
        setups.append(f'⟨{alloc},{fix},⟨{head},{enter},{test}⟩⟩')
    return f"""
def boot : Pass.Boot := ⟨{tmp}, {choose},
  {setups[0]},
  {setups[1]}⟩

theorem boot_valid : boot.Valid image masks pass0 pass6 := by
  simp only [Pass.Boot.Valid,Pass.Init.Valid,Pass.CallSite.Valid,Pass.Head.Body,Piece.Valid]
  repeat' first | apply And.intro | decide

theorem pipeline (e : Env) {{l : Count.Layout}} (z : Scatter.Target l)
    (xs : List Nat) (s : S) (pre : Pass.InputState z e xs s) (init : Pass.MaskEntry masks xs s) :
    let r := Pass.pickRoute pass0 pass6 xs
    ∃ u, steps (program image e) (Pass.maskCost masks xs.length +
      boot.cost (Radix.dense xs) r l.len) s = some u ∧
      Pass.Control s u (Pass.allocations xs s) ∧ Pass.Entry r z (Pass.active xs) xs u (l.len/r.count.n) := by
  have h := masks_valid
  unfold Mask.Code.Valid Piece.Valid at h
  simp only [block_ext bare (program image e) rfl] at h
  exact Pass.pipeline image e boot masks pass0 pass6 boot_valid
    (Pass.transport (p := bare) (q := program image e) rfl _ pass0_valid)
    (Pass.transport (p := bare) (q := program image e) rfl _ pass6_valid) h z xs s pre init

#print axioms pipeline
"""


def loop_schedule():
    return """
def loops : Pass.Loops :=
  ⟨masks,boot,pass0,pass6,
   [(bridge0,pass1),(bridge1,pass2),(bridge2,pass3),(bridge3,pass4),(bridge4,pass5)],
   [(bridge6,pass7)]⟩

theorem loops_valid (e : Env) : loops.Valid image e := by
  have mc := masks_valid
  unfold Mask.Code.Valid Piece.Valid at mc
  simp only [block_ext bare (program image e) rfl] at mc
  have lift := Pass.transport (p := bare) (q := program image e) rfl
  refine ⟨mc,boot_valid,?_,rfl,?_,rfl⟩
  · simp only [loops,Pass.Sequence]
    exact ⟨lift _ pass0_valid,by unfold Pass.Route.Silent;decide,rfl,rfl,bridge0_valid,
      lift _ pass1_valid,by unfold Pass.Route.Silent;decide,rfl,rfl,bridge1_valid,
      lift _ pass2_valid,by unfold Pass.Route.Silent;decide,rfl,rfl,bridge2_valid,
      lift _ pass3_valid,by unfold Pass.Route.Silent;decide,rfl,rfl,bridge3_valid,
      lift _ pass4_valid,by unfold Pass.Route.Silent;decide,rfl,rfl,bridge4_valid,
      lift _ pass5_valid,by unfold Pass.Route.Silent;decide,rfl,rfl⟩
  · simp only [loops,Pass.Sequence]
    exact ⟨lift _ pass6_valid,by unfold Pass.Route.Silent;decide,rfl,rfl,bridge6_valid,lift _ pass7_valid,by unfold Pass.Route.Silent;decide,rfl,rfl⟩

theorem loops_result (e : Env) {l : Count.Layout} (z : Scatter.Target l)
    (xs : List Nat) (s : S) (pre : Pass.InputState z e xs s) (init : Pass.MaskEntry masks xs s)
    (large : 2 ≤ xs.length) (scratch : Nat → Radix.Buffer) :
    ∃ t, steps (program image e) (loops.steps xs) s = some t ∧ t.pc = loops.exit xs ∧
      t.trap = false ∧ array t.read l.src l.len = Radix.runtimeSort xs scratch :=
  Pass.loops_result image e loops (loops_valid e) z xs s pre init large scratch

#print axioms loops_result
"""


def function_route(info, parts):
    """Find the prologue and both cleanup edges by their physical branches."""
    image = Fragments(info)
    start = image.start
    wide = parts[4][0][0]
    gates = [pc for pc in range(start, wide, 4)
             if image.word(pc) & 0xff00001f == 0x54000002]
    first, select = gates
    entry = image.target(first)
    vector = image.target(select)
    jump, = [pc for pc in range(select+4, vector, 4) if image.word(pc) >> 26 == 5]
    scalar = image.piece(select+4, jump, 'smallOps')
    setup = image.piece(entry, select, 'setupOps')
    seed = image.piece(vector, wide, 'wideOps')
    # The sparse scalar exit branches over the dense stages.
    sparse = parts[6+5*5+4][-1][0]+4
    dense = parts[6+5*7+4][-1][0]+4
    edge = next(pc for pc in range(sparse, dense, 4) if image.word(pc) >> 26 == 5)
    branch = image.piece(sparse, edge, '[]')
    call, = [pc for pc in range(dense, image.end, 4)
             if image.word(pc) >> 26 == 37 and image.call_target(pc) == image.stubs[3]]
    move, = [pc for pc in range(call+4, image.end, 4) if image.word(pc) == 0xaa1403e0]
    hist = image.piece(dense, call, 'freeOps 21')
    tmp = image.piece(call+4, move+4, 'freeOps 20')
    return f"""
def prologueCode : Prologue := ⟨{setup}, {scalar}, {seed}⟩
def cleanupCode : Cleanup := ⟨{branch}, {hist}, {tmp}⟩
def body : Body := ⟨route,prologueCode,loops,cleanupCode,tailRoute⟩

theorem init_valid : prologueCode.Valid bare route masks := by
  simp only [Prologue.Valid,Piece.Valid]
  repeat' first | apply And.intro | decide

theorem cleanup_valid : cleanupCode.Valid image tailRoute := by
  simp only [Cleanup.Valid,Piece.Valid]
  repeat' first | apply And.intro | decide

theorem body_valid (e : Env) : body.Valid image e := by
  have r := route_valid
  have i := init_valid
  unfold Route.Valid at r
  unfold Prologue.Valid Piece.Valid at i
  simp only [block_ext bare (program image e) rfl] at r i
  refine ⟨rfl,r,i,loops_valid e,cleanup_valid,tail_valid,?_⟩
  intro xs
  simp only [body,Pass.Loops.exit,Pass.Loops.first,Pass.Loops.rest,Pass.pickRoute,loops]
  split <;> simp only [Pass.stop,Pass.Route.endPC] <;> split <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem machine_result (e : Env) (s : S) (h : ABI image s e) (scratch : Nat → Radix.Buffer) :
    let xs := input (project s)
    ∃ t, steps (program image e) (body.cost xs) s = some t ∧
      t.trap = false ∧ t.pc = s.get 30 ∧ t.sp = s.sp ∧
      (∀ j, 19 ≤ j → j ≤ 29 → t.get j = s.get j) ∧
      t.calls = (history e xs).reverse ++ s.calls ∧
      array t.read (s.get 0) (s.get 1) = Radix.runtimeSort xs scratch :=
  machine image e body (body_valid e) s h scratch

theorem sort_refinement (e : Env) (s : S) (h : ABI image s e) (scratch : Nat → Radix.Buffer) :
    ∃ t r, steps (program image e) (body.cost (input (project s))) s = some t ∧
      executeSort kernel (project s) e.tmp e.hist e.volatile = .returned r ∧
      t.trap = false ∧ t.pc = r.pc ∧ t.sp = r.cpu.sp ∧
      (∀ j, 19 ≤ j → j ≤ 29 → t.get j = r.cpu.reg j) ∧
      t.calls = r.calls.reverse ++ s.calls ∧
      protocol (layout (project s) e.tmp e.hist (plan kernel (input (project s)))) .empty r.calls = true ∧
      array t.read (s.get 0) (s.get 1) = array r.cpu.mem (s.get 0) (s.get 1) ∧
      array t.read (s.get 0) (s.get 1) = Radix.runtimeSort (input (project s)) scratch :=
  refinement image e body (body_valid e) kernel ⟨vector_ok,ready⟩ s h scratch

#print axioms machine_result
#print axioms sort_refinement
"""


def allocation_faults(info):
    """Bind the three allocation failures to their common physical BRK."""
    image = Fragments(info)
    checks = [pc for pc in range(image.start, image.end, 4)
              if image.word(pc) & 0xff00001f == 0xb4000000]
    require(len(checks) == 3, 'expected three allocation checks')
    target, = {image.target(pc) for pc in checks}
    stop = next(pc for pc in range(target, image.end, 4) if image.word(pc) != 0xd503201f)
    return f"""
def fault : Piece := {image.piece(target, stop, '[]')}

theorem faults_valid (e : Env) : Pass.Faults (program image e) body.loops.boot fault := by
  have h : BreakAt bare fault := by
    unfold BreakAt Piece.Valid
    exact ⟨by decide,by decide,by decide,by decide⟩
  unfold BreakAt Piece.Valid at h
  rw [block_ext bare (program image e) rfl] at h
  exact ⟨h,rfl,rfl,rfl⟩

theorem sort_outcome (e : Env) (s : S) (pre : CallABI image s e)
    (scratch : Nat → Radix.Buffer) :
    ∃ t, steps (program image e) (outcomeCost body fault e (input (project s))) s = some t ∧
      Matches image e fault s t kernel scratch
        (executeSort kernel (project s) e.tmp e.hist e.volatile) :=
  outcome image e body (body_valid e) fault (faults_valid e) kernel ⟨vector_ok,ready⟩ s pre scratch

#print axioms sort_outcome
"""


def mesh_entry(library, info):
    """Recover the slice guard, range loop and edge builder up to both sort calls."""
    src = Image(library)
    start = src.symbols['_rattle_entry']
    path = src.path(start)
    limit, null = [pc for pc in path if src.ins[pc][0] in ('b.hi', 'tbnz')][:2]
    compare = next(pc for pc in path if src.ins[pc][0] != 'stp')
    scan = path[path.index(null)+1:]
    empty, first, second, third = [pc for pc in scan
                                   if src.ins[pc][0] in ('cbz', 'b.hs', 'b.lo')][:4]
    cursor = src.edge(third)
    require(src.edge(first) == src.edge(second) == third+4, 'split range rejection')
    target = src.edge(limit)
    require(src.edge(null) == target, 'split mesh guard exits')
    trap = src.resolve(target)
    require(src.ins[trap][0] == 'brk' and cursor < trap, 'invalid mesh fault block')
    view = (start, [src.words[pc] for pc in range(start, trap+4, 4)], info[2])
    piece = Fragments(view).piece

    def until(begin, op):
        end = src.path(begin, stop=lambda name, _: name == op)[-1]
        require(src.ins[end][0] == op, f'missing {op} in mesh caller')
        return end

    allocation = src.edge(empty)
    call = until(allocation, 'bl')
    check = until(call+4, 'cbz')
    bypass = until(check+4, 'cbz')
    loop = until(bypass+4, 'cbnz')
    head = src.edge(loop)
    guards = [pc for pc in src.path(head, stop=lambda name, _: name == 'cbnz')
              if src.ins[pc][0] == 'b.hs']
    bound, ab, bc = guards
    full = until(loop+4, 'bl')
    skip = src.edge(bypass)
    short = until(skip, 'bl')
    require(src.edge(full) == src.edge(short) == info[0], 'unexpected sort callee')
    return declaration(view, 'caller') + f"""
def meshCode : Mesh.Code :=
  ⟨{piece(start, compare, 'Mesh.stores')},
   {piece(compare, limit, 'Mesh.guardOps')},
   {piece(limit+4, null, '[]')},
   {piece(null+4, cursor, 'Mesh.args')},
   {piece(target, trap, '[]')}⟩

def callerProgram : Program := ⟨fetch caller,fun _ => none⟩

def rangeCode : Mesh.RangeCode :=
  ⟨{piece(cursor, empty, 'Mesh.rangeHead')},
   {piece(empty+4, first, 'Mesh.checkOps 0')},
   {piece(first+4, second, 'Mesh.checkOps 4')},
   {piece(second+4, third, 'Mesh.thirdOps')}, {src.edge(empty)}, {src.edge(first)}⟩

theorem range_valid : rangeCode.Valid callerProgram := by
  constructor <;> first | decide | (simp only [Piece.Valid]; repeat' first | apply And.intro | decide)

theorem mesh_valid : meshCode.Valid callerProgram ∧ meshCode.setup.endPC = rangeCode.head.pc := by
  simp only [Mesh.Code.Valid,Mesh.Saves,BreakAt,Piece.Valid]
  repeat' first | apply And.intro | decide

theorem mesh_entry (s : S) (pc : s.pc = caller.start) (live : s.trap = false)
    (stack : Mesh.Stack s) (tris : List Closure.Triangle) (vertices : Fin (2^32))
    (h : Mesh.Arguments s tris vertices) :
    ∃ t, steps callerProgram (meshCode.cost s) s = some t ∧ Mesh.Ready meshCode s t ∧
      t.get 12 = tris.length ∧ t.get 2 % 2^32 = vertices.val ∧
      Mesh.Slice t (t.get 9) tris ∧ tris.length*3*8 < 2^63 ∧
      ∀ (i : Fin tris.length) (j : Fin 3),
        let a := t.get 9+i.val*12+j.val*4
        t.get 9 ≤ a ∧ a+4 ≤ t.get 9+tris.length*12 ∧ a%4 = 0 ∧ a+4 ≤ A64.M :=
  Mesh.entry _ _ mesh_valid.1 s pc live stack tris vertices h

theorem mesh_reject (s : S) (pc : s.pc = caller.start) (live : s.trap = false)
    (stack : Mesh.Stack s) (bad : Mesh.invalid s) :
    ∃ t, steps callerProgram (meshCode.cost s) s = some t ∧ t.trap = true ∧
      t.pc = meshCode.fault.endPC ∧ Mesh.Frame s t ∧ t.calls = s.calls ∧ step callerProgram t = none :=
  Mesh.reject _ _ mesh_valid.1 s pc live stack bad

theorem mesh_range (s : S) (pc : s.pc = caller.start) (live : s.trap = false)
    (stack : Mesh.Stack s) (xs : List Closure.Triangle) (n : Fin (2^32))
    (h : Mesh.Arguments s xs n) :
    ∃ t, Mesh.Runs callerProgram s t ∧ Mesh.Frame s t ∧ t.trap = false ∧ t.calls = s.calls ∧
      t.get 0 = s.get 0 ∧ t.get 1 = xs.length ∧ Mesh.Slice t (t.get 0) xs ∧
      ((t.pc = rangeCode.good ∧ Mesh.AllIn n.val xs) ∨
       (t.pc = rangeCode.bad ∧ ¬ Mesh.AllIn n.val xs)) :=
  Mesh.entry_scan _ _ mesh_valid.1 _ range_valid mesh_valid.2 s pc live stack xs n h

def builder : Mesh.Builder :=
  ⟨⟨{piece(allocation, call, 'Mesh.allocOps')}, {piece(call+4, check, '[]')}, {target}⟩,
    {piece(check+4, bypass, 'Mesh.saveBuffer')},
    {piece(bypass+4, head, 'Mesh.initEdges')},
    ⟨{piece(head, bound, 'Mesh.initialCheck')},
     {piece(bound+4, ab, 'Mesh.firstEdge')},
     {piece(ab+4, bc, 'Mesh.secondEdge')},
     {piece(bc+4, loop, 'Mesh.lastEdge')}, {target}⟩,
    {piece(loop+4, full, 'Mesh.sortArgs false')},
    {piece(skip, short, 'Mesh.sortArgs true')}, {info[0]}, meshCode.fault⟩

theorem builder_valid (e : Env) : builder.Valid (program caller e) caller.malloc := by
  constructor
  all_goals try apply Mesh.EdgeCode.Valid.mk
  all_goals first | decide | (simp only [Pass.CallSite.Valid, BreakAt, Piece.Valid,
    block_ext (program caller e) callerProgram rfl]; repeat' first | apply And.intro | decide)

theorem mesh_edges (e : Env) (s : S) (pc : s.pc = rangeCode.good) (live : s.trap = false)
    (xs : List Closure.Triangle) (count : s.get 1 = xs.length) (ptr : s.get 0 < A64.M)
    (data : Mesh.Slice s (s.get 0) xs) (cap : xs.length*24 < A64.M) (small : e.tmp < A64.M)
    (storage : e.tmp ≠ 0 → Mesh.Storage s e.tmp xs.length) :
    ∃ t, Mesh.Runs (program caller e) s t ∧
      if e.tmp = 0 then
        Pass.Halt builder.fault s t (.malloc (Mesh.bytes xs.length)::s.calls) ∧
        step (program caller e) t = none
      else Mesh.Transfer builder s t e.tmp xs :=
  Mesh.edges_outcome caller e builder (builder_valid e) (by decide) s pc live xs count ptr
    data cap small storage

theorem mesh_prefix (e : Env) (s : S) (pc : s.pc = caller.start) (live : s.trap = false)
    (stack : Mesh.Stack s) (xs : List Closure.Triangle) (n : Fin (2^32))
    (h : Mesh.Arguments s xs n) (small : e.tmp < A64.M)
    (fresh : e.tmp ≠ 0 → Mesh.Storage (Mesh.push s) e.tmp xs.length) :
    ∃ t, Mesh.Runs (program caller e) s t ∧
      ((¬ Mesh.AllIn n.val xs ∧ t.pc = rangeCode.bad ∧ t.trap = false ∧ t.calls = s.calls) ∨
       (Mesh.AllIn n.val xs ∧ ∃ u, Mesh.Frame s u ∧ u.calls = s.calls ∧
        Mesh.Slice u (s.get 0) xs ∧
        if e.tmp = 0 then
          Pass.Halt builder.fault u t (.malloc (Mesh.bytes xs.length)::s.calls) ∧
          step (program caller e) t = none
        else Mesh.Transfer builder u t e.tmp xs)) := by
  have valid : meshCode.Valid (program caller e) := by
    simpa only [Mesh.Code.Valid,Mesh.Saves,BreakAt,Piece.Valid,
      block_ext (program caller e) callerProgram rfl] using mesh_valid.1
  have scan : rangeCode.Valid (program caller e) := by
    constructor <;> first | decide | (simp only [Piece.Valid,
      block_ext (program caller e) callerProgram rfl]; repeat' first | apply And.intro | decide)
  obtain ⟨u,run,frame,ok,log,base,len,data,out⟩ :=
    Mesh.entry_scan _ _ valid _ scan mesh_valid.2 s pc live stack xs n h
  rcases out with ⟨good,inside⟩|⟨bad,outside⟩
  · have storage : e.tmp ≠ 0 → Mesh.Storage u e.tmp xs.length := by
      intro nz
      have f := fresh nz
      have saved := Mesh.saved s stack
      refine ⟨f.aligned,f.cap,?_,?_⟩
      · rw [base]
        exact f.source
      · rw [frame.sp,← saved.sp];exact f.stack
    have cap := h.capacity
    unfold Mesh.limit at cap
    obtain ⟨t,path,result⟩ := mesh_edges e u good ok xs len (by rw [base];exact h.ptr)
      data (by unfold A64.M;omega) small storage
    rw [base] at data
    rw [log] at result
    exact ⟨t,run.thenRun path,Or.inr ⟨inside,u,frame,log,data,result⟩⟩
  · exact ⟨u,run,Or.inl ⟨outside,bad,ok,log⟩⟩

#print axioms mesh_prefix
#print axioms mesh_edges
#print axioms mesh_range
#print axioms mesh_entry
#print axioms mesh_reject
"""


def step_proofs(info, parts):
    routes = short_route(info) + mask_routes(info, parts) + scan_routes(info) + count_routes(parts) + scatter_routes(parts)
    routes += pass_routes(info, parts) + bridge_routes(info, parts) + boot_routes(info, parts)
    routes += loop_schedule() + function_route(info, parts) + allocation_faults(info)
    return declaration(info) + routes + """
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
  for r in scatters do
    let base := (r.pc - image.start) / 4
    let some ix := (List.range r.ops.length).find? (fun i =>
        let w := image.words[base+i]!
        w &&& 0xffe0ffe0 == 0xf8207800 + Scatter.dest r.stage * 32)
      | throw <| IO.userError "missing physical output store"
    let expected := some (r.ops ++ [A64.ISA.Op.test r.pc 1])
    unless block (program image env) (r.ops.length+1) r.pc == expected do
      throw <| IO.userError "incorrect scatter witness"
    for (i,mask) in [(ix,1),(ix,32),(ix,65536),(r.ops.length,32)] do
      let changed := image.words[base+i]! ^^^ mask
      let mutant := {{image with words := image.words.setIfInBounds (base+i) changed}}
      if block (program mutant env) (r.ops.length+1) r.pc == expected then
        throw <| IO.userError "accepted a changed scatter store or back edge"
      if i == ix then
        let caught ← try
          Scatter.replay mutant r true
          pure false
        catch _ => pure true
        unless caught do throw <| IO.userError "scatter replay missed a corrupted store"
  IO.println s!"rejected {{4*scatters.length}} scatter mutations"
  checkRun ((List.range 31).map fun i => (30-i)%4 * 2^32 + i%3)
  let large := 12000 :: List.replicate 12000 0
  let big := initial large
  let .exhausted _ := inspect (program image env) (big.get 30) 24000 big
    | throw <| IO.userError "expected the old fixed budget to exhaust"
  checkRun large
  IO.println "PC execution and fault checks passed"
"""
