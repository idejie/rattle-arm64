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
    scans = []
    for pc, (op, operand) in sort.items():
        if op != 'b.ne':
            continue
        start = int(operand, 16)
        if start >= pc or not sort[start][1].endswith('[x21, x8]'):
            continue
        scans.append(trace(sort, start, pc))
    require(len(scans) == 8, 'expected one prefix scan per radix pass')
    require(view[at['lookup']-8] == ('b.ne', hex(at['pairs'])), 'bad adjacent back edge')
    require(view[at['pairs']+8] == ('b.eq', hex(at['reject'])), 'bad duplicate exit')
    pairs = trace(view, at['pairs'], at['lookup']-8)
    reject = walk(view.image, view.image.edge(view.physical[at['pairs']+8]),
                  view.physical[at['reject']])
    return packs + [rotate], loop, finish, pairs, *scans, reject


def certificate(parts):
    def words(items):
        return '['+', '.join(hex(w) for w in items)+']'

    def locations(items):
        return '['+', '.join(f'({pc:#x},{w:#x})' for pc, w in items)+']'

    shared, body, finish, pairs, *scans, reject = parts
    rows = ',\n   '.join(locations(row) for row in scans)
    ab, bc, ca, rotate = map(hex, shared)
    return f"""import A64Pairs

namespace Linked

def extracted : Option A64.Code := do
  let ab ← A64.decode {ab}
  let bc ← A64.decode {bc}
  let ca ← A64.decode {ca}
  let flip ← A64.decode {rotate}
  let loop ← A64.decodeLoop {locations(body)}
  let last ← {words(finish)}.mapM A64.decode
  return ⟨ab, bc, ca, flip, loop, last⟩

def adjacent := A64.decodeLoopWithExit {locations(reject)} {locations(pairs)}

def scans : Option (List (List A64.Op)) :=
  [{rows}].mapM A64.decodeLoop

theorem checked (scratch : Nat → Radix.Buffer) (n : Nat) (tris : List Closure.Triangle)
    (cap : tris.length ≤ (2^63-1)/24) :
    ∃ code lo hi pairs, extracted = some code ∧ adjacent = some pairs ∧
      scans = some (List.replicate 6 lo ++ List.replicate 2 hi) ∧
      (A64.mesh code lo hi pairs scratch n tris = true ↔ Closure.Closed n tris) := by
  refine ⟨A64.expected, A64.scanBody false, A64.scanBody true, A64.pairBody, ?_, ?_, ?_,
    A64.mesh_refine scratch n tris cap⟩ <;> decide

#print axioms checked

end Linked
"""
