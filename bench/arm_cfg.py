"""Recover A64 paths from linked symbols, branch edges and call sites.

Keep physical addresses for raw-word certificates. Only the symbolic evaluator
uses a compact linear numbering of the recovered paths.
"""
import hashlib
import json
from pathlib import Path
import re
import subprocess


def require(ok, message):
    if not ok:
        raise ValueError(message)


def conditional(op):
    return op.startswith('b.') or op in ('cbz', 'cbnz', 'tbz', 'tbnz')


class Image:
    def __init__(self, path):
        report = json.loads(Path(str(path)+'.json').read_text())
        require(report['theorem_table_matched'], 'build with --theorem first')
        require(report['binary_sha256'] == hashlib.sha256(path.read_bytes()).hexdigest(),
                'library changed since build')
        self.words, self.ins, self.symbols = {}, {}, {}
        for line in subprocess.check_output(['otool', '-t', path], text=True).splitlines()[2:]:
            addr, *row = line.split()
            for i, word in enumerate(row):
                self.words[int(addr, 16)+4*i] = int(word, 16)
        pending = []
        for line in subprocess.check_output(['otool', '-tvV', path], text=True).splitlines()[2:]:
            if line.endswith(':'):
                pending.append(line[:-1])
                continue
            addr, op, *args = line.split(None, 2)
            pc = int(addr, 16)
            require(pc in self.words and pc not in self.ins, 'invalid text map')
            for name in pending:
                self.symbols[name] = pc
            pending.clear()
            self.ins[pc] = (op, args[0] if args else '')
        require(self.words.keys() == self.ins.keys(), 'incomplete disassembly')

    def edge(self, pc):
        op, args = self.ins[pc]
        word = self.words[pc]
        if op in ('b','bl'):
            require(word >> 26 == (5 if op == 'b' else 37), 'bad direct branch')
            bits, shift = 26, 0
        else:
            bits, shift = (14 if op.startswith('tb') else 19), 5
        delta = (word >> shift) & ((1 << bits)-1)
        if delta >> (bits-1):
            delta -= 1 << bits
        dest = pc+4*delta
        label = args.split(', ')[-1]
        printed = self.symbols.get(label)
        if printed is None:
            printed = int(label, 16)
        require(dest == printed, 'branch operand disagrees with encoding')
        return dest

    def resolve(self, pc):
        seen = set()
        while True:
            require(pc in self.ins and pc not in seen, 'invalid or cyclic branch veneer')
            seen.add(pc)
            op, args = self.ins[pc]
            if op == 'nop' and self.words[pc] == 0xd503201f:
                pc += 4
            elif op == 'b' and 'symbol stub' not in args:
                pc = self.edge(pc)
            else:
                return pc

    def target(self, pc):
        return self.resolve(self.edge(pc))

    def path(self, start, *, until=None, stop=None):
        """Follow fall-through and direct jumps, retaining conditional edges."""
        result, seen = [], set()
        pc = self.resolve(start)
        while pc != until:
            require(pc not in seen, 'unbounded fall-through path')
            seen.add(pc)
            result.append(pc)
            op, args = self.ins[pc]
            if stop and stop(op, args):
                return result
            if op in ('ret', 'brk', 'b'):
                require(until is None and stop is None, 'early exit')
                return result
            pc = self.resolve(pc+4)
        return result


class Program(dict):
    """Linear view of named paths with checked jumps across noncontiguous blocks."""
    def __init__(self, image, paths, labels):
        super().__init__()
        self.image = image
        self.physical = {}
        virtual = {}
        for path in paths:
            for pc in path:
                require(pc not in virtual, 'overlapping proof regions')
                pos = len(self)*4
                virtual[pc] = pos
                self.physical[pos] = pc
                self[pos] = image.ins[pc]
            if image.ins[path[-1]][0] not in ('b','brk','ret'):
                nxt = image.resolve(path[-1]+4)
                self[4*len(self)] = ('jump', nxt)
        for pos, (op, args) in self.items():
            if op in ('b','bl') and 'symbol stub' in args:
                self[pos] = op, args.split('; ')[-1]
            elif op == 'jump':
                self[pos] = ('b', hex(virtual[args]))
            elif conditional(op):
                dest = image.target(self.physical[pos])
                self[pos] = op, args.rsplit(', ', 1)[0]+', '+hex(virtual[dest]) if ', ' in args else hex(virtual[dest])
        self.at = {name: virtual[pc] for name, pc in labels.items()}

    def unique(self, op, start=0, end=None):
        pos, = [k for k, (inst, _) in self.items() if inst == op and k >= start
                and (end is None or k < end)]
        return pos


def frame(image, prologue, ends):
    """Check that stack-only spills and restores are inverse operations."""
    saved = []
    for pc in prologue:
        op, args = image.ins[pc]
        require(op == 'stp', 'expected stack pair save')
        m = re.fullmatch(r'(x\d+), (x\d+), \[sp, #(-?0x[0-9a-f]+)\](!?)', args)
        require(m and bool(m[4]) == (not saved), 'unsupported save addressing')
        if not saved:
            size = -int(m[3], 0)
            require(size > 0 and size % 16 == 0, 'invalid frame size')
        else:
            require(int(m[3], 0) == len(saved)*16, 'invalid stack slot')
        saved.append((m[1], m[2]))
    require(len(set(r for pair in saved for r in pair)) == 2*len(saved), 'duplicate spill')
    require(saved and size == len(saved)*16 and saved[-1] == ('x29','x30'), 'invalid frame')
    for end in ends:
        require(len(end) == len(saved), 'incomplete restore')
        for i, pc in enumerate(reversed(end)):
            a, b = saved[i]
            addr = f'[sp, #{i*16:#x}]' if i else f'[sp], #{size:#x}'
            require(image.ins[pc] == ('ldp', f'{a}, {b}, {addr}'), 'mismatched restore')
    return {r for pair in saved for r in pair}


def closure(image):
    ins = image.ins
    gate = image.path(image.symbols['_rattle_entry'])
    require(ins[gate[-1]] == ('ret',''), 'missing early return')
    branches = lambda path: [pc for pc in path if conditional(ins[pc][0])]
    limit, null, empty, x, y, repeat = branches(gate)
    trap = image.target(limit)
    require(image.target(null) == trap and image.target(y) == image.target(x), 'invalid guards')
    require(ins[trap] == ('brk','#0x1'), 'missing entry trap')
    # The two calls converge on the duplicate scan or the success block.
    def through_call(start):
        before = image.path(start, stop=lambda op,arg: op == 'bl' and arg == '_sort')
        require(image.edge(before[-1]) == image.symbols['_sort'], 'unexpected sort target')
        after = image.path(before[-1]+4, stop=lambda op,_: conditional(op))
        return before+after
    alloc = through_call(image.target(empty))
    failure, zero, cap1, cap2, cap3, edge_repeat, nonempty = branches(alloc)
    require(all(image.target(pc) == trap for pc in (failure, cap1, cap2, cap3)), 'invalid traps')
    empty_sort = through_call(image.target(zero))
    success = image.target(empty_sort[-1])
    adjacent = image.path(image.target(nonempty), stop=lambda op,_: op == 'b.ne')
    duplicate, adj_repeat = branches(adjacent)
    reverse = image.path(adjacent[-1]+4, stop=lambda op,_: op == 'b.ne')
    lookup = image.path(image.target(reverse[-1]), until=reverse[0])
    search_repeat, miss, invalid, mismatch, done = branches(lookup)
    require(image.target(miss) == image.target(mismatch) == image.target(duplicate)
            and image.target(invalid) == trap and image.target(done) == success, 'invalid lookup exits')
    reject = image.path(image.target(duplicate), stop=lambda op,_: op == 'mov')
    accept = image.path(success)
    release = image.resolve(reject[-1]+4)
    require(ins[accept[-1]] == ('ret','') and release == image.resolve(success+4), 'return join')
    malloc, = [pc for pc in alloc if ins[pc][0] == 'bl' and ins[pc][1].endswith('stub for: _malloc')]
    free, = [pc for pc in accept if ins[pc][0] == 'bl' and ins[pc][1].endswith('stub for: _free')]
    first = next(pc for pc in gate if ins[pc][0] != 'stp')
    early = image.target(x)
    require(gate[gate.index(early)-1] == repeat, 'invalid range exit')
    restore = image.resolve(image.resolve(free+4)+4)
    saved = frame(image, gate[:gate.index(first)], [gate[gate.index(early)+1:-1],
                                                   accept[accept.index(restore):-1]])
    require(saved == {'x19','x20','x21','x22','x29','x30'}, 'unsupported entry saves')
    labels = dict(gate=first, trap=trap, rows=image.target(repeat), early=early,
                  early_end=image.resolve(early+4), alloc=alloc[0], malloc=malloc,
                  init=image.resolve(malloc+4), edges=image.target(edge_repeat),
                  args=image.resolve(edge_repeat+4), continuation=image.resolve(
                      next(pc for pc in alloc if ins[pc] == ('bl','_sort'))+4),
                  empty=empty_sort[0], empty_call=next(pc for pc in empty_sort if ins[pc][0]=='bl'),
                  adjacent=adjacent[0], pairs=image.target(adj_repeat), reverse=reverse[0],
                  reject=reject[0], accept=success, release=release, free=free,
                  returned=image.resolve(free+4), restore=restore,
                  lookup=lookup[0], search=image.target(search_repeat), found=image.resolve(search_repeat+4))
    labels['sort'] = next(pc for pc in alloc if ins[pc] == ('bl','_sort'))
    labels['empty_return'] = image.resolve(labels['empty_call']+4)
    require(image.resolve(empty_sort[-1]+4) == adjacent[0] and
            image.resolve(reverse[-1]+4) == reject[0], 'invalid join')
    code = Program(image, [gate, alloc, empty_sort+adjacent, lookup+reverse+reject, accept, [trap]], labels)
    at = code.at
    stores = [k for k, (op, _) in code.items() if op in ('str','stur')]
    require(len(stores) == 3 and all(at['edges'] <= k < at['args'] for k in stores),
            'unexpected write outside edge construction')
    calls = [k for k, (op, _) in code.items() if op == 'bl']
    require(calls == [at[k] for k in ('malloc','sort','empty_call','free')], 'unexpected calls')
    for start, end, protected in [
            ('gate', 'early', (0, 1, 2)), ('rows', 'early', (8,)),
            ('init', 'edges', (20,)), ('edges', 'args', (10, 19, 20)),
            ('args', 'sort', (19,)), ('continuation', 'empty', (19, 20)),
            ('empty', 'empty_call', (19,)), ('empty_return', 'adjacent', (19, 20)),
            ('adjacent', 'reject', (19, 20)), ('lookup', 'found', (8, 9)),
            ('reverse', 'reject', (8,)), ('reject', 'free', (19,))]:
        for k in range(at[start], at[end], 4):
            op, args = code[k]
            if conditional(op) or op in ('b', 'cmp', 'ccmp', 'str', 'stur'):
                continue
            for dst in args.split(', ')[:2 if op == 'ldp' else 1]:
                require(re.fullmatch('[xw][0-9]+', dst) and int(dst[1:]) not in protected,
                        f'unexpected write to {dst} in {start}')
    return code


def sorting(image):
    ins = image.ins
    branch = lambda op, _: conditional(op)
    gate = image.path(image.symbols['_sort'])
    small, = [pc for pc in gate if conditional(ins[pc][0])]
    begin = next(pc for pc in gate if ins[pc][0] != 'stp')
    big = image.path(image.target(small), stop=branch)
    vector = image.path(image.target(big[-1]), stop=lambda op,_: op == 'b.eq')
    vector_end, vector_skip = [pc for pc in vector if conditional(ins[pc][0])]
    tail = image.path(vector_skip+4, stop=lambda op,_: op == 'b.ne')
    short = image.path(big[-1]+4, until=tail[0])
    choose = image.path(tail[-1]+4, stop=lambda op,_: op == 'b.lo')
    sparse = image.path(choose[-1]+4)
    dense = image.path(image.target(choose[-1]))
    shared = set(sparse).intersection(dense)
    cleanup = next(pc for pc in sparse if pc in shared)
    sparse = sparse[:sparse.index(cleanup)]
    trap = image.target(next(pc for pc in choose if ins[pc][0] == 'cbz'))
    require(ins[gate[-1]] == ('ret', '') and ins[dense[-1]][0] == 'b', 'unexpected sort exits')
    def call(path, symbol):
        pc, = [k for k in path if ins[k][0] == 'bl' and ins[k][1].endswith('stub for: _'+symbol)]
        return pc
    free = call(dense, 'free')
    saved = frame(image, gate[:gate.index(begin)], [gate[gate.index(small)+1:-1],
                                                   dense[dense.index(free)+2:-1]])
    require(saved == {f'x{i}' for i in (*range(19,27),29,30)}, 'unsupported sort saves')
    malloc = call(choose, 'malloc')
    labels = dict(gate=begin, restore=image.resolve(small+4), big=big[0], short=short[0],
                  vector=vector[0], group=image.target(vector_end), group_end=vector_end,
                  fold=image.resolve(vector_end+4), skip=vector_skip, tail=tail[0],
                  scalar=image.target(tail[-1]), scalar_end=tail[-1], choose=choose[0],
                  malloc=malloc, allocated=image.resolve(malloc+4), sparse=sparse[0],
                  dense=dense[0], sparse_alloc=call(sparse,'calloc'), dense_alloc=call(dense,'calloc'),
                  cleanup=cleanup, tailcall=dense[-1], trap=trap)
    return Program(image, [gate, big+short, vector+tail+choose+sparse, dense, [trap]], labels)
