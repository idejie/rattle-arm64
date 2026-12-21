"""Symbolically check optimized A64 radix loop bodies against scalar passes.

Assume the caller supplies disjoint, valid buffers and the stated live registers
at each cut point. Model offsets in bytes relative to each buffer. This checker
does not establish the loop-entry conditions or the surrounding control flow.
"""
from pathlib import Path
import re
import subprocess
import sys

import z3 as z

from rtm_arm_check import bv, disassemble, require


def loops(path):
    disassemble(path)  # Require the reviewed text image and theorem-table match.
    text = subprocess.check_output(['otool', '-tvV', path], text=True)
    code, result = {}, []
    for line in text.split('_sort:\n')[1].splitlines():
        addr, op, *args = line.split(None, 2)
        pc = int(addr, 16)
        code[pc] = (op, args[0] if args else '')
        if op == 'b.ne' and int(args[0], 16) < pc:
            start = int(args[0], 16)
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
    from functools import reduce
    from operator import and_, or_

    for pc, expected in [(0x628, ('b.ne', '0x5fc')), (0x660, ('b.eq', '0x680')),
                         (0x67c, ('b.ne', '0x66c')), (0x5cc, ('b', '0x664'))]:
        require(code[pc] == expected, 'unreviewed mask branch')
    n, p, remaining, union, common = z.BitVecs('n p remaining union common', 64)
    groups = n & ~7
    init = Reduction(dict(x22=n, x19=p)).run(code, 0x5d0, 0x5fc)
    checks = [init.reg['x8'] == groups, init.reg['x9'] == p+32, init.reg['x10'] == groups]
    small = Reduction({}).run(code, 0x5c0, 0x5cc)
    checks.extend([small.reg['x8'] == 0, small.reg['x21'] == 0, small.reg['x23'] == -1])
    regs = dict(x9=p+32, x10=remaining, x8=groups, x22=n)
    accumulators = [('v1', 'v5', 'v6', 'v7'), ('v0', 'v2', 'v3', 'v4')]
    for names, identity in zip(accumulators, (0, -1)):
        for name in names:
            checks.append(init.reg[name] == identity)
            regs[name] = z.BitVec(name, 128)
    vec = Reduction(regs).run(code, 0x5fc, 0x628)
    require(len(vec.reads) == 8, 'expected eight keys')
    checks.extend(offset == p+8*i for i, offset in enumerate(vec.reads))
    checks.extend([vec.reg['x9'] == p+96, vec.reg['x10'] == remaining-8,
                   vec.eq == (remaining == 8)])
    keys = [vec.input[p+8*i] for i in range(8)]
    for names, op in zip(accumulators, (or_, and_)):
        for i, name in enumerate(names):
            pair = z.Concat(keys[2*i+1], keys[2*i])
            checks.append(vec.reg[name] == op(regs[name], pair))
    vec.run(code, 0x62c, 0x660)
    for names, op, dest in zip(accumulators, (or_, and_), ('x21', 'x23')):
        lanes = [z.Extract(k+63, k, regs[name]) for name in names for k in (0, 64)]
        checks.append(vec.reg[dest] == reduce(op, lanes+keys))
    checks.append(vec.eq == (n == groups))
    tail = Reduction(dict(x19=p, x22=n, x8=groups)).run(code, 0x664, 0x66c)
    checks.extend([tail.reg['x8'] == p+8*groups, tail.reg['x9'] == n-groups])
    step = Reduction(dict(x8=p, x9=remaining, x21=union, x23=common)).run(code, 0x66c, 0x67c)
    checks.extend([step.reg['x8'] == p+8, step.reg['x9'] == remaining-1,
                   step.eq == (remaining == 1), step.reg['x21'] == union | step.input[p],
                   step.reg['x23'] == common & step.input[p]])
    solver = z.Solver()
    solver.set(timeout=15000)
    solver.add(z.Not(z.And(*checks)))
    require(solver.check() == (z.sat if negative else z.unsat), 'mask reduction check failed')


def main(path):
    code, bodies = loops(path)
    check_reduction(code)
    bad_mask = code.copy()
    bad_mask[0x638] = ('ext.16b', 'v5, v1, v1, #0x0')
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
