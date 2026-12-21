"""Symbolically check optimized A64 radix loop bodies against scalar passes.

Assume the caller supplies disjoint, valid buffers and the stated live registers
at each cut point. Model offsets in bytes relative to each buffer. The control
checks summarize loops and assume the specified behavior of library calls.
"""
from pathlib import Path
import re
from arm_cfg import Image, sorting
import sys

import z3 as z

from rtm_arm_check import State, bv, require


def loops(path):
    code = sorting(Image(path))
    result = []
    for pc, (op, operand) in code.items():
        if op == 'b.ne' and int(operand, 16) < pc:
            start = int(operand, 16)
            result.append([code[k] for k in range(start, pc, 4)])
    require(len(result) == 42, 'unexpected sort loop layout')
    return code, result[2:]


def number(s):
    require(s.startswith('#'), 'expected immediate')
    return int(s[1:], 0)


class Machine:
    def __init__(self, regs, spaces, memory):
        self.reg = regs.copy()
        self.spaces = spaces
        self.mem = memory.copy()
        self.trace = {space: [] for space in memory}
        self.ne = None

    def get(self, arg):
        return bv(number(arg)) if arg.startswith('#') else self.reg[arg]

    def memory_op(self, op, text):
        registers, address = text.split(', [')
        parts, post = address.split(']')
        base, *index = parts.split(', ')
        space = self.spaces[base]
        offset = self.get(base)
        if index:
            require(index[1:] in ([], ['lsl #3']), 'unknown addressing mode')
            offset += self.get(index[0]) << (3 if len(index) == 2 else 0)
        names = registers.split(', ')
        require(len(names) == (2 if op == 'ldp' else 1), 'bad memory op')
        for reg in names:
            require(re.fullmatch('x[0-9]+', reg) and reg not in self.spaces, 'invalid register')
            if op == 'str':
                value = self.get(reg)
                self.mem[space] = z.Store(self.mem[space], offset, value)
            else:
                value = z.Select(self.mem[space], offset)
                self.reg[reg] = value
            self.trace[space].append((op == 'str', offset, value))
            offset += 8
        if post:
            require(post.startswith(', #'), 'bad writeback')
            self.reg[base] += number(post[2:])

    def run(self, body):
        for op, text in body:
            if op in ('ldp', 'ldr', 'str'):
                self.memory_op(op, text)
                continue
            args = text.split(', ')
            if op == 'cmp':
                require(args[2:] in ([], ['lsl #12']), 'bad compare')
                self.ne = self.get(args[0]) != self.get(args[1]) << (12 if len(args) == 3 else 0)
                continue
            dest, left, right, *extra = args
            a, b = self.get(left), self.get(right)
            require(not extra or op == 'ubfx', 'unexpected shift')
            if op == 'ubfx':
                shift, width = number(right), number(extra[0])
                require(0 < width <= 64-shift, 'invalid bit field')
                value = z.LShR(a, shift) & ((1 << width)-1)
            elif op == 'lsr':
                value = z.LShR(a, b)
            elif op == 'and':
                value = a & b
            elif op == 'add':
                value = a+b
            elif op in ('sub', 'subs'):
                value = a-b
                if op == 'subs':
                    self.ne = value != 0
            else:
                raise ValueError(f'unknown A64 instruction {op}')
            self.reg[dest] = value
        require(self.ne is not None, 'missing loop condition')


def transition(body, stage, phase):
    """Compare a whole unrolled group, including accesses in each memory region."""
    word = z.BitVecSort(64)
    mem = {name: z.Array(name, word, word) for name in ('src', 'dst', 'hist')}
    expected = {key: [] for key in mem}
    remaining, cursor, union_mask, prefix = z.BitVecs('remaining cursor mask prefix', 64)
    regs = {'x21': bv(0), 'x23': union_mask, 'x26': union_mask & 0xffffffff}
    spaces = {'x21': 'hist'}
    scan = phase == 2
    scatter = phase > 2
    tail = phase in (1, 4)
    # The first, last and compact-low passes have wider unrolled groups.
    wide = stage in (0, 5, 6)
    group = 1 if scan or tail else ((5 if wide else 3) if scatter else (6 if wide else 5))
    after = {}
    if scan:
        total = 'x9' if stage < 6 else 'x10'
        regs.update(x8=cursor, x9=cursor+8*remaining)
        regs[total] = prefix
        expected['hist'] = [(False, cursor, mem['hist'][cursor]), (True, cursor, prefix)]
        after.update(x8=cursor+8)
        after[total] = prefix+mem['hist'][cursor]
    else:
        if tail:
            pointer, offset = 'x9', 0
            regs['x8'] = remaining
            after['x8'] = remaining-1
        elif group == 3:
            pointer, offset = 'x12', 16
            regs.update(x9=cursor, x11=cursor+remaining)
            after['x9'] = cursor+group
        else:
            pointer, offset = 'x11', (24 if group == 6 else 16)
            regs.update(x10=-cursor, x12=-cursor-remaining)
            after['x10'] = -cursor-group
        spaces[pointer] = 'src'
        regs[pointer] = bv(offset)
        after[pointer] = bv(offset+8*group)
        dest = 'x20' if stage % 2 == 0 else 'x19'
        spaces[dest] = 'dst'
        regs[dest] = bv(0)
        hist = mem['hist']
        for i in range(group):
            key = mem['src'][bv(i*8)]
            digit = (z.LShR(key, 11*stage) & 2047 if stage < 6 else
                     z.LShR(key & union_mask, 32*(stage-6)) & 0xffffffff)
            slot = digit*8
            pos = hist[slot]
            expected['src'].append((False, bv(i*8), key))
            expected['hist'].extend([(False, slot, pos), (True, slot, pos+1)])
            if scatter:
                expected['dst'].append((True, pos*8, key))
            hist = z.Store(hist, slot, pos+1)

    # Preserve the source, destination, length, mask and histogram registers
    # throughout the summarized count, scan and scatter bodies.
    for op, args in body:
        if op not in ('str', 'cmp'):
            for name in args.split(', ')[:2 if op == 'ldp' else 1]:
                require(name.startswith('x') and int(name[1:]) < 19, 'callee-saved register write')
    machine = Machine(regs, spaces, mem)
    machine.run(body)
    claims = [machine.ne == (remaining != group)]
    for name, initial in regs.items():
        claims.append(machine.reg[name] == after.get(name, initial))
    for space, events in expected.items():
        actual = machine.trace[space]
        require(len(events) == len(actual), f'wrong access count in {space}')
        for (write, addr, value), (store, at, data) in zip(events, actual):
            require(write == store, 'wrong memory access direction')
            claims.extend([addr == at, value == data])
    assumptions = [z.UGE(remaining, group), z.ULT(remaining, 1 << 60)]
    if scan and stage < 6:
        assumptions.append(cursor+8*remaining == 16384)
    return assumptions, z.And(*claims)


def check(body, stage, phase, negative=False):
    hypotheses, claim = transition(body, stage, phase)
    solver = z.Solver()
    solver.set(timeout=15000)
    solver.add(*hypotheses)
    require(solver.check() == z.sat, 'inconsistent loop assumptions')
    solver.add(z.Not(claim))
    result = solver.check()
    require(result == (z.sat if negative else z.unsat), f'pass {stage} phase {phase}: {result}')


class Reduction:
    """A64 vector pairs, lane rotations and scalar tail in the mask reduction."""
    def __init__(self, registers):
        self.reg = registers.copy()
        self.input = z.Array('keys', z.BitVecSort(64), z.BitVecSort(64))
        self.reads = []
        self.eq = None

    def get(self, arg):
        return bv(number(arg)) if arg.startswith('#') else self.reg[arg]

    def load(self, offset):
        self.reads.append(offset)
        return self.input[offset]

    def run(self, code, start, stop):
        for pc in range(start, stop, 4):
            op, text = code[pc]
            dest, *args = text.split(', ')
            if op == 'ldp':
                other, address, off = args
                require(address in ('[x9', '[x9]') and dest.startswith('q') and
                        other.startswith('q'), 'unexpected pair load')
                base = self.reg['x9']
                if address == '[x9]':
                    self.reg['x9'] += number(off)
                else:
                    base += number(off.removesuffix(']'))
                for name in (dest, other):
                    low, high = self.load(base), self.load(base+8)
                    self.reg['v'+name[1:]] = z.Concat(high, low)
                    base += 16
                continue
            if op == 'ldr':
                require(args[0] == '[x8]', 'unexpected tail load')
                self.reg[dest] = self.load(self.reg['x8'])
                self.reg['x8'] += number(args[1])
                continue
            if op == 'movi.2d':
                self.reg[dest] = z.Concat(self.get(args[0]), self.get(args[0]))
                continue
            if op == 'fmov':
                self.reg[dest] = z.Extract(63, 0, self.reg['v'+args[0][1:]])
                continue
            if op == 'cmp':
                self.eq = self.get(dest) == self.get(args[0])
                continue
            a = self.get(args[0])
            if op == 'mov':
                self.reg[dest] = a
                continue
            b = self.get(args[1])
            if op == 'ext.16b':
                shift = 8*number(args[2])
                value = z.Extract(shift+127, shift, z.Concat(b, a))
            elif op in ('add', 'sub', 'subs'):
                require(args[2:] in ([], ['lsl #3']), 'unexpected arithmetic shift')
                if args[2:]:
                    b = b << 3
                value = a+b if op == 'add' else a-b
                if op == 'subs':
                    self.eq = value == 0
            elif op in ('and', 'orr', 'and.16b', 'orr.16b', 'and.8b', 'orr.8b'):
                value = a & b if op.startswith('and') else a | b
                if op.endswith('.8b'):
                    value = z.ZeroExt(64, z.Extract(63, 0, value))
            else:
                raise ValueError(f'unsupported reduction instruction {op}')
            self.reg[dest] = value
        return self


def check_reduction(code, negative=False):
    at = code.at
    from functools import reduce
    from operator import and_, or_

    for pc, expected in [(at['group_end'], ('b.ne', hex(at['group']))), (at['skip'], ('b.eq', hex(at['choose']))),
                         (at['scalar_end'], ('b.ne', hex(at['scalar']))), (at['vector']-4, ('b', hex(at['tail'])))]:
        require(code[pc] == expected, 'unreviewed mask branch')
    n, p, remaining, union, common = z.BitVecs('n p remaining union common', 64)
    groups = n & ~7
    init = Reduction(dict(x22=n, x19=p)).run(code, at['vector'], at['group'])
    checks = [init.reg['x8'] == groups, init.reg['x9'] == p+32, init.reg['x10'] == groups]
    small = Reduction({}).run(code, at['short'], at['vector']-4)
    checks.extend([small.reg['x8'] == 0, small.reg['x21'] == 0, small.reg['x23'] == -1])
    regs = dict(x9=p+32, x10=remaining, x8=groups, x22=n)
    accumulators = [('v1', 'v5', 'v6', 'v7'), ('v0', 'v2', 'v3', 'v4')]
    for names, identity in zip(accumulators, (0, -1)):
        for name in names:
            checks.append(init.reg[name] == identity)
            regs[name] = z.BitVec(name, 128)
    vec = Reduction(regs).run(code, at['group'], at['group_end'])
    require(len(vec.reads) == 8, 'expected eight keys')
    checks.extend(offset == p+8*i for i, offset in enumerate(vec.reads))
    checks.extend([vec.reg['x9'] == p+96, vec.reg['x10'] == remaining-8,
                   vec.eq == (remaining == 8)])
    keys = [vec.input[p+8*i] for i in range(8)]
    for names, op in zip(accumulators, (or_, and_)):
        for i, name in enumerate(names):
            pair = z.Concat(keys[2*i+1], keys[2*i])
            checks.append(vec.reg[name] == op(regs[name], pair))
    vec.run(code, at['fold'], at['skip'])
    for names, op, dest in zip(accumulators, (or_, and_), ('x21', 'x23')):
        lanes = [z.Extract(k+63, k, regs[name]) for name in names for k in (0, 64)]
        checks.append(vec.reg[dest] == reduce(op, lanes+keys))
    checks.append(vec.eq == (n == groups))
    tail = Reduction(dict(x19=p, x22=n, x8=groups)).run(code, at['tail'], at['scalar'])
    checks.extend([tail.reg['x8'] == p+8*groups, tail.reg['x9'] == n-groups])
    step = Reduction(dict(x8=p, x9=remaining, x21=union, x23=common)).run(code, at['scalar'], at['scalar_end'])
    checks.extend([step.reg['x8'] == p+8, step.reg['x9'] == remaining-1,
                   step.eq == (remaining == 1), step.reg['x21'] == union | step.input[p],
                   step.reg['x23'] == common & step.input[p]])
    solver = z.Solver()
    solver.set(timeout=15000)
    solver.add(z.Not(z.And(*checks)))
    require(solver.check() == (z.sat if negative else z.unsat), 'mask reduction check failed')


def check_schedule(code, pc, stage, scatter, negative=False):
    """Validate a division-by-constant sequence and its bulk/tail dispatch.

    Use unbounded integers for the unsigned high product and prove the two
    floor inequalities, avoiding bit blasting a symbolic 128-bit product.
    """
    wide = stage in (0, 5, 6)
    width = (5 if wide else 3) if scatter else (6 if wide else 5)
    src = 'x20' if stage % 2 else 'x19'
    size = 'x23' if stage < 6 else 'x24'
    index, tail = ('x9', 'x10') if width == 3 else ('x10', 'x9')

    def expect(at, op, args):
        require(code[at] == (op, args), f'unreviewed schedule at {at:#x}: {code[at]}')

    def immediate(at, op, prefix):
        inst, args = code[at]
        require(inst == op and args.startswith(prefix), f'unreviewed constant at {at:#x}')
        return number(args[len(prefix):])

    if stage in (0, 6) and not scatter:
        expect(pc-12, 'sub', f'{size}, x22, #0x1')
        expect(pc-16, 'mov', f'{index}, #0x0')
    else:
        expect(pc-12, 'mov', f'{index}, #0x0')
    base = immediate(pc-8, 'mov', 'x8, ') % (1 << 64)
    low = immediate(pc-4, 'movk', 'x8, ')
    require(0 <= low < 65536, 'bad MOVK')
    multiplier = (base & ~65535) | low
    expect(pc, 'umulh', f'x8, {size}, x8')
    shift = immediate(pc+4, 'lsr', 'x8, x8, ')
    require(0 <= shift < 64, 'bad quotient shift')
    scale = 1 << (64+shift)
    if width == 6:
        expect(pc+8, 'mov', 'w9, #0x6')
        expect(pc+12, 'msub', f'x8, x8, x9, {size}')
    else:
        expect(pc+8, 'add', f'x8, x8, x8, lsl #{1 if width == 3 else 2}')
        expect(pc+12, 'sub', f'x8, {size}, x8')
    expect(pc+16, 'add', f'{tail}, x8, #0x1')
    expect(pc+20, 'cmp', f'{tail}, #{width:#x}')
    expect(pc+24, 'csinc', 'x8, xzr, x8, eq')
    expect(pc+28, 'cmp', f'{size}, #{width-1:#x}')
    skip = int(code[pc+32][1], 16)
    expect(pc+32, 'b.lo', hex(skip))
    expect(pc+36, 'mov', f'{index}, #0x0')
    if width == 3:
        expect(pc+40, 'sub', 'x11, x22, x8')
        expect(pc+44, 'add', f'x12, {src}, #0x10')
    else:
        expect(pc+40, 'add', f'x11, {src}, #{24 if width == 6 else 16:#x}')
        expect(pc+44, 'sub', 'x12, x8, x22')
        expect(skip-4, 'neg', 'x10, x10')
    expect(skip-(4 if width == 3 else 8), 'b.ne', hex(pc+48))
    expect(skip, 'cmp', f'{tail}, #{width:#x}')
    exit_pc = int(code[skip+4][1], 16)
    expect(skip+4, 'b.eq', hex(exit_pc))
    expect(skip+8, 'add', f'x9, {src}, {index}, lsl #3')
    latch, = [addr for addr, ins in code.items() if ins == ('b.ne', hex(skip+12))]
    if latch+4 != exit_pc:
        # A shared cleanup block may require an explicit jump on fall-through.
        expect(latch+4, 'b', hex(exit_pc))

    q, r = z.Ints('quotient residue')
    n = width*q + r + 1
    product = (n-1)*multiplier
    rest = z.If(r+1 == width, 0, r+1)
    bulk = n-rest
    solver = z.Solver()
    solver.set(timeout=10000)
    solver.add(q >= 0, r >= 0, r < width, n >= 2, n < 1 << 60)
    require(solver.check() == z.sat, 'inconsistent length bounds')
    solver.add(z.Not(z.And(
        q*scale <= product, product < (q+1)*scale,
        q*width <= n-1, q*width < 1 << 64,
        rest >= 0, rest < width, bulk >= 0, bulk % width == 0,
        (n-1 < width-1) == (bulk == 0), (r+1 == width) == (rest == 0),
        bulk*8 < 1 << 63, bulk + rest == n)))
    require(solver.check() == (z.sat if negative else z.unsat), f'bad schedule at {pc:#x}')
    first = pc-16 if stage in (0, 6) and not scatter else pc-12
    return first, exit_pc


def check_control(code, regions, negative=False):
    """Connect scheduled passes with the reviewed setup, calls and cleanup.

    Treat allocation, zeroing and free as ABI calls with their usual contracts.
    Each counted group, prefix scan and scatter is summarized at its exit.
    """
    at = code.at
    n, src, tmp, hist, union, common = z.BitVecs('n src tmp hist union common', 64)
    assumptions = [z.UGE(n, 2), z.ULT(n, 1 << 60)]
    claims = []
    mask = union ^ common
    lo, hi = mask & 0xffffffff, z.LShR(mask, 32)
    largest = z.If(z.UGT(lo, hi), lo, hi)
    compact = z.And(z.ULT(largest, 65536), z.ULT(largest, n))

    def call(pc, target, op='bl'):
        inst, text = code[pc]
        require(inst == op and text.endswith('symbol stub for: _'+target),
                f'unexpected runtime call at {pc:#x}')

    gate = State(dict(x0=src, x1=n)).run(code, at['gate'], at['restore'])
    require(z.is_true(z.simplify(gate.outcomes([(at['big'], z.UGE(n, 2))]))), 'small input guard')
    gate.branches.clear()
    gate.run(code, at['big'], at['short'])
    claims.extend([gate.outcomes([(at['vector'], z.UGE(n, 8))]), gate.reg['x19'] == src,
                   gate.reg['x22'] == n])
    state = State(dict(x19=src, x22=n, x21=union, x23=common))
    state.run(code, at['choose'], at['malloc'])
    call(at['malloc'], 'malloc')
    claims.append(state.reg['x0'] == n*8)
    state.reg['x0'] = tmp
    state.run(code, at['allocated'], at['sparse'])
    claims.extend([state.outcomes([(at['trap'], tmp == 0), (at['dense'], compact)]),
                   state.reg['x20'] == tmp, state.reg['x23'] == mask,
                   state.reg['x26'] == lo, state.reg['x8'] == largest])
    for dense, start, alloc, stages in [(False, at['sparse'], at['sparse_alloc'], range(6)),
                                        (True, at['dense'], at['dense_alloc'], range(6, 8))]:
        size = (largest+1)*8 if dense else bv(16384)
        s = State(state.reg).run(code, start, alloc)
        call(alloc, 'calloc')
        claims.extend([s.reg['x0'] == 1, s.reg['x1'] == size])
        s.reg['x0'] = hist
        s.run(code, alloc+4, alloc+12)
        claims.extend([s.outcomes([(at['trap'], hist == 0)]), s.reg['x21'] == hist])
        pc = alloc+12
        for stage in stages:
            (count_start, scan_start), (scatter_start, end) = regions[2*stage:2*stage+2]
            if stage != stages.start:
                s = State(s.reg).run(code, pc, count_start-4)
                call(count_start-4, 'bzero')
                claims.extend([s.reg['x0'] == hist, s.reg['x1'] == size])
            else:
                require(pc == count_start, 'unexpected first count entry')
            # Discard all caller-saved registers at each summarized loop exit.
            # The count setup installs n-1 once for all schedules on this path.
            preserved = {f'x{i}': s.reg[f'x{i}'] for i in range(19, 27) if f'x{i}' in s.reg}
            size_reg = 'x24' if dense else 'x23'
            if stage == stages.start:
                preserved[size_reg] = n-1
            claims.extend([preserved[size_reg] == n-1, preserved['x22'] == n,
                           preserved['x19'] == src, preserved['x20'] == tmp,
                           preserved['x21'] == hist])
            if dense:
                claims.extend([preserved['x23'] == mask, preserved['x26'] == lo])
            s = State(preserved)
            scan_top = scan_start + (12 if dense else 8)
            s.run(code, scan_start, scan_top)
            claims.extend([s.reg['x8'] == 0, s.reg['x10' if dense else 'x9'] == 0])
            if dense:
                claims.append(s.reg['x9'] == size)
            require(code[scatter_start-4] == ('b.ne', hex(scan_top)), 'unexpected scan exit')
            pc = end
        require(pc == at['cleanup'], 'missing cleanup')
        s.run(code, pc, pc+4)
        call(pc+4, 'free')
        claims.append(s.reg['x0'] == hist)
        s.run(code, pc+8, pc+12)
        claims.append(s.reg['x0'] == tmp)
        call(at['tailcall'], 'free', 'b')
    require(code[at['trap']] == ('brk', '#0x1'), 'missing allocation failure trap')
    solver = z.Solver()
    solver.set(timeout=15000)
    solver.add(*assumptions, z.Not(z.And(*claims)))
    require(solver.check() == (z.sat if negative else z.unsat), 'sort control check failed')


def main(path):
    code, bodies = loops(path)
    schedules = [pc for pc, (op, _) in code.items() if op == 'umulh']
    require(len(schedules) == 16, 'unexpected number of radix schedules')
    regions = [check_schedule(code, pc, i//2, i%2) for i, pc in enumerate(schedules)]
    check_control(code, regions)
    from copy import copy
    at = code.at
    wrong_size = copy(code)
    wrong_size[at['dense']+4] = ('add', 'x1, x25, #0x0')
    check_control(wrong_size, regions, negative=True)
    print('A64 sort control and allocation arguments passed, including one negative control')
    bad_divisor = code.copy()
    bad_divisor[schedules[0]-4] = ('movk', 'x8, #0xaaaa')
    check_schedule(bad_divisor, schedules[0], 0, False, negative=True)
    print('16 A64 bulk/tail schedules and one negative control passed')
    check_reduction(code)
    bad_mask = copy(code)
    bad_mask[code.unique('ext.16b', at['fold'], next(k for k, v in code.items() if v[0] == 'fmov'))] = ('ext.16b', 'v5, v1, v1, #0x0')
    check_reduction(bad_mask, negative=True)
    for i, body in enumerate(bodies):
        check(body, *divmod(i, 5))
    # Keep the instruction structure but change the digit and cursor increments.
    for i, op, old, new in [(0, 'and', '#0x7ff', '#0x3ff'), (2, 'add', '#0x8', '#0x10'),
                            (3, 'add', '#0x1', '#0x2')]:
        bad = bodies[i].copy()
        j = next(j for j, (inst, args) in enumerate(bad) if inst == op and args.endswith(old))
        bad[j] = op, bad[j][1].replace(old, new)
        check(bad, *divmod(i, 5), negative=True)
    print('42 A64 sort loop transitions and 4 negative controls passed')


if __name__ == '__main__':
    main(Path(sys.argv[1]))
