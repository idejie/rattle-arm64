"""Instantiate the Lean refinement with words from the linked A64 image."""
from arm_cfg import Image, closure, sorting, require


def trace(view, start, latch):
    image = view.image
    end = view.physical[latch]
    pc = image.edge(end)
    require(image.resolve(pc) == view.physical[start], 'wrong loop entry')
    return walk(image, pc, end)


def walk(image, pc, end):
    rows = {}
    while pc not in rows:
        rows[pc] = image.words[pc]
        if pc == end:
            return list(rows.items())
        pc = image.edge(pc) if image.ins[pc][0] == 'b' else pc+4
    raise ValueError('cycle inside loop trace')


def sort_shell(view):
    """Keep all non-loop words and resolve relocations against named blocks."""
    at, image = view.at, view.image
    loops = [(int(arg, 16), pc) for pc, (op, arg) in view.items()
             if op == 'b.ne' and int(arg, 16) < pc]
    require(len(loops) == 42, 'unexpected loop count')
    starts = {start: (i, end) for i, (start, end) in enumerate(loops)}
    targets = {at['gate']+4: at['big'], at['short']-4: at['vector'],
               at['skip']: at['choose'], at['allocated']: at['trap'],
               at['sparse']-4: at['dense'], at['sparse_alloc']+4: at['trap'],
               at['dense_alloc']+4: at['trap']}
    for stage in range(8):
        for phase in (0, 3):
            j = 2+stage*5+phase
            bulk, latch = loops[j]
            tail, end = loops[j+1]
            targets[bulk-16] = tail-12
            targets[tail-8] = end+4 if end+4 in view.physical else at['cleanup']
    stubs = {'_malloc': 0, '_calloc': 1, '_bzero': 2, '_free': 3}
    words, edges = [], []
    pc = 0
    while pc < 4*len(view):
        op, arg = view[pc]
        if pc in starts:
            i, end = starts[pc]
            words.append(2**32+i)
            pc = end+4
            continue
        if pc not in view.physical:
            require((pc, op, arg) in ((at['vector']-4, 'b', hex(at['tail'])),
                                       (at['dense']-4, 'b', hex(at['cleanup']))),
                    'unexpected fall-through edge')
            pc += 4
            continue
        word = image.words[view.physical[pc]]
        if pc in targets:
            require(int(arg.split(', ')[-1], 16) == targets.pop(pc), 'incorrect sort branch')
            actual = view.physical[pc]
            dest = view.physical[int(arg.split(', ')[-1], 16)]
            path = walk(image, image.edge(actual), dest)[:-1]
            edges.append((actual, word, dest, path))
            word &= 0xff00001f
        elif op in ('bl', 'b'):
            name = arg.split()[-1]
            require(word >> 26 == (37 if op == 'bl' else 5), 'wrong call encoding')
            require(op == 'bl' or name == '_free', 'unexpected tail call')
            actual = view.physical[pc]
            stub = int(image.ins[actual][1].split()[0], 16)
            edges.append((actual, word, stub, []))
            word = 2**33 + (stubs[name] if op == 'bl' else 4)
        words.append(word)
        pc += 4
    require(not targets, 'incomplete sort control flow')
    return edges, words


def extract(path):
    view = closure(Image(path))
    at = view.at
    def instruction(pc):
        return view.image.words[view.physical[pc]]

    def segment(first, end):
        return [instruction(i) for i in range(first, end, 4)]

    packs = [instruction(i) for i in range(at['edges'], at['args'], 4) if view[i][0] == 'orr']
    require(len(packs) == 3, 'expected three edge packs')
    rotate = instruction(view.unique('ror', at['reverse'], at['reject']))
    loop = trace(view, at['search'], at['found']-4)
    require(view[at['found']-4] == ('b.ne', hex(at['search'])), 'invalid search back edge')
    finish = segment(at['found'], view.unique('cinc', at['found'], at['reverse']))
    sort = sorting(view.image)
    loops = []
    for pc, (op, operand) in sort.items():
        if op == 'b.ne' and int(operand, 16) < pc:
            loops.append(trace(sort, int(operand, 16), pc))
            if len(loops) == 1:
                horizontal = [sort.image.words[sort.physical[k]] for k in range(pc+4, pc+52, 4)]
    require(len(loops) == 42, 'expected mask reduction and eight five-loop passes')
    require(view[at['lookup']-8] == ('b.ne', hex(at['pairs'])), 'bad adjacent back edge')
    require(view[at['pairs']+8] == ('b.eq', hex(at['reject'])), 'bad duplicate exit')
    pairs = trace(view, at['pairs'], at['lookup']-8)
    reject = walk(view.image, view.image.edge(view.physical[at['pairs']+8]),
                  view.physical[at['reject']])
    return packs + [rotate], loop, finish, pairs, *loops, *sort_shell(sort), horizontal, reject


def words(items):
    return '['+', '.join(hex(w) for w in items)+']'


def locations(items):
    return '['+', '.join(f'({pc:#x},{w:#x})' for pc, w in items)+']'


def blocks(parts):
    for stage in range(8):
        wide = stage in (0, 5, 6)
        for phase, size in ((0, 6 if wide else 5), (1, 1), (3, 5 if wide else 3), (4, 1)):
            row = parts[6+5*stage+phase]
            yield stage, phase, size, f'decodeBlock {size} {20-stage%2} {locations(row)}'


def proposals(parts):
    # The interpreter only proposes witnesses. The kernel checks every decoding.
    return 'import A64Sort\nopen A64.Data\n' + ''.join(
        f'#eval IO.println ((reprStr ({expr})).replace "\\n" " ")\n'
        for _, _, _, expr in blocks(parts))


def witnesses(output):
    rows = output.splitlines()
    require(len(rows) == 32 and all(r.startswith('some [') for r in rows),
            'unexpected data loop decoding: '+output[:300])
    return [r[5:].replace('A64.Data.Ins.', '.') for r in rows]


def phase_code(parts, ops):
    items = list(blocks(parts))
    for i in range(8):
        for index, role in enumerate(('count', 'scatter')):
            j = 4*i+2*index
            _, k, size, _ = items[j]
            start = 6+5*i+k
            yield f'''def {role}{i} : Phase :=
  ⟨⟨{ops[j]}, {ops[j+1]}, {size}⟩,
    {locations(parts[start])},
    {locations(parts[start+1])}⟩

theorem {role}{i}_ok : {role}{i}.Valid {i} {str(bool(index)).lower()} := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · intro src m s initial; rfl
  · intro src m s initial; rfl
'''
        yield f'''def stage{i} : Stage := ⟨count{i}, scatter{i}, {locations(parts[8+5*i])}⟩
theorem stage{i}_ok : stage{i}.Valid {i} := ⟨count{i}_ok, scatter{i}_ok, by decide⟩
'''


def certificate(parts, ops, machine_proof=''):
    shared, body, finish, pairs, vector, scalar = parts[:6]
    horizontal, reject = parts[-2:]
    edges = ',\n  '.join(f'({pc:#x},{w:#x},{dest:#x},{locations(path)})'
                           for pc, w, dest, path in parts[-4])
    stages = '\n'.join(phase_code(parts, ops))
    table = '\n'.join(f'  | {i} => stage{i}' for i in range(8))
    cases = ' ∨ '.join(f'i = {i}' for i in range(8))
    split = '|'.join(['rfl']*8)
    proofs = '\n'.join(f'  · exact stage{i}_ok' for i in range(8))
    ab, bc, ca, rotate = map(hex, shared)
    return f"""import A64Outcome
import A64MeshEntry

namespace Linked
open A64.Data
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def extracted : Option A64.Code := do
  let ab ← A64.decode {ab}
  let bc ← A64.decode {bc}
  let ca ← A64.decode {ca}
  let flip ← A64.decode {rotate}
  let loop ← A64.decodeLoop {locations(body)}
  let last ← {words(finish)}.mapM A64.decode
  return ⟨ab, bc, ca, flip, loop, last⟩

def adjacent := A64.decodeLoopWithExit {locations(reject)} {locations(pairs)}

def vector : Trace := {locations(vector)}
def scalarTrace : Trace := {locations(scalar)}
def finishMask := {words(horizontal)}

theorem vector_ok : VectorCode vector scalarTrace finishMask := by
  exact ⟨by decide, by decide, by decide⟩

{stages}
def table : Table
{table}
  | _ => stage0

theorem ready (i : Nat) (h : i < 8) : (table i).Valid i := by
  have cases : {cases} := by omega
  rcases cases with {split}
{proofs}

theorem sorted (xs : List Nat) (scratch : Nat → Radix.Buffer)
    (size : xs.length * 8 < 2^63) (valid : ∀ x ∈ xs, x < A64.M) :
    VectorCode vector scalarTrace finishMask ∧ (∀ i, i < 8 → (table i).Valid i) ∧
    machineSort vector scalarTrace finishMask table xs scratch = Radix.runtimeSort xs scratch :=
  ⟨vector_ok, ready, machine_eq _ _ _ vector_ok table ready xs scratch size valid⟩

theorem checked (scratch : Nat → Radix.Buffer) (n : Nat) (tris : List Closure.Triangle)
    (cap : tris.length ≤ (2^63-1)/24) :
    ∃ code pairs, extracted = some code ∧ adjacent = some pairs ∧
      VectorCode vector scalarTrace finishMask ∧ (∀ i, i < 8 → (table i).Valid i) ∧
      (machineMesh vector scalarTrace finishMask table code pairs scratch n tris = true ↔ Closure.Closed n tris) := by
  refine ⟨A64.expected, A64.pairBody, ?_, ?_, vector_ok, ready,
    machine_mesh _ _ _ vector_ok table ready scratch n tris cap⟩ <;> decide

def edges : List Edge := [{edges}]
theorem edges_ok : edges.all edgeOK = true := by decide

def shell : List Nat := {words(parts[-3])}
def kernel : Kernel := ⟨vector, scalarTrace, finishMask, table⟩

theorem shape : shell = expectedShell := by decide

theorem function_result (c : CPU) (tmp hist : Nat) (volatile : Radix.Buffer)
    (scratch : Nat → Radix.Buffer) (pre : Normal kernel c tmp hist) :
    shell = expectedShell ∧ edges.all edgeOK = true ∧ kernel.Valid ∧
    ∃ r, executeSort kernel c tmp hist volatile = .returned r ∧
      preserved c r.cpu ∧ r.pc = c.reg 30 ∧
      array r.cpu.mem (c.reg 0) (c.reg 1) = Radix.runtimeSort (input c) scratch ∧
      protocol (layout c tmp hist (plan kernel (input c))) .empty r.calls = true ∧
      ∀ a, Outside (layout c tmp hist (plan kernel (input c))) a →
        (a < c.sp-80 ∨ c.sp ≤ a) → r.cpu.mem a = c.mem a := by
  have ok : kernel.Valid := ⟨vector_ok, ready⟩
  obtain ⟨r, ret, saved, pc, result⟩ := returns kernel ok c tmp hist volatile scratch pre
  exact ⟨shape, edges_ok, ok, r, ret, saved, pc, result, releases _ _ _ _ _ _ ret,
    fun a ext stack => noninterference _ _ _ _ _ _ ret a ext stack pre.1⟩

#print axioms function_result
#print axioms sorted
#print axioms checked

{machine_proof}
end Linked
"""
