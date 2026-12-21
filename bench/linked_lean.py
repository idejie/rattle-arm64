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
    return packs + [rotate], loop, finish, pairs, *loops, horizontal, reject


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


def certificate(parts, ops):
    shared, body, finish, pairs, vector, scalar = parts[:6]
    horizontal, reject = parts[-2:]
    stages = '\n'.join(phase_code(parts, ops))
    table = '\n'.join(f'  | {i} => stage{i}' for i in range(8))
    cases = ' ∨ '.join(f'i = {i}' for i in range(8))
    split = '|'.join(['rfl']*8)
    proofs = '\n'.join(f'  · exact stage{i}_ok' for i in range(8))
    ab, bc, ca, rotate = map(hex, shared)
    return f"""import A64Sort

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

#print axioms sorted
#print axioms checked

end Linked
"""
