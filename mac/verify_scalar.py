"""Prove total return-value equivalence for a small unsigned MIR / A64 subset."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys

import z3 as z

from backend import require
from rtm import Module

WIDTH = {'u8': 8, 'u16': 16, 'u32': 32}


def mir_result(fn, args):
    faults = []

    def run(body, env, path):
        def read(op):
            if isinstance(op, tuple):
                return z.BitVecVal(op[1], WIDTH[op[0]])
            return env[op]

        for stmt in body:
            match stmt:
                case ('if', test, yes, no):
                    cond = read(test)
                    a = run(yes, env.copy(), z.And(path, cond))
                    b = run(no, env.copy(), z.And(path, z.Not(cond)))
                    env = {k: z.If(cond, a[k], b[k]) for k in a.keys() & b.keys()}
                    continue
                case ('set', dest, ('cast', 4, src, dst, op)):
                    require(WIDTH[dst] >= WIDTH[src], 'only widening casts')
                    value = z.ZeroExt(WIDTH[dst]-WIDTH[src], read(op))
                case ('set', dest, ('copy', op)):
                    value = read(op)
                case ('set', dest, ('binary', code, mode, ty, lhs, rhs)):
                    x, y = read(lhs), read(rhs)
                    w = WIDTH[ty]
                    require(x.size() == y.size() == w, 'operand width')
                    if code == 25:
                        value = z.UGT(x, y)
                    elif code in (10, 11, 12):
                        value = (x & y, x | y, x ^ y)[code-10]
                    else:
                        require(mode == 0 and code in (0, 1, 2), 'unsupported arithmetic')
                        a, b = z.ZeroExt(w, x), z.ZeroExt(w, y)
                        wide = (a+b, a-b, a*b)[code]
                        faults.append(z.And(path, z.Extract(2*w-1, w, wide) != 0))
                        value = z.Extract(w-1, 0, wide)
                case _:
                    raise ValueError(f'unsupported scalar MIR {stmt}')
            env[dest] = value
        return env

    require(fn.body[-1][0] == 'return', 'expected final return')
    env = run(fn.body[:-1], dict(enumerate(args)), z.BoolVal(True))
    op = fn.body[-1][1]
    result = z.BitVecVal(op[1], WIDTH[op[0]]) if isinstance(op, tuple) else env[op]
    require(result.size() == WIDTH[fn.result], 'wrong return width')
    return result, faults


def words(path):
    symbols = subprocess.check_output(['nm', path], text=True).splitlines()
    start, = [int(s.split()[0], 16) for s in symbols if s.endswith(' T _rattle_entry')]
    lines = subprocess.check_output(['otool', '-t', path], text=True).splitlines()
    code = {}
    for line in lines[2:]:
        addr, *row = line.split()
        for i, word in enumerate(row):
            code[int(addr, 16)+4*i] = int(word, 16)
    result = []
    while start in code:
        result.append(code[start])
        if code[start] == 0xd65f03c0:
            return result
        start += 4
    raise ValueError('no RET in entry')


def arm_result(code, args):
    # Darwin extends narrow unsigned arguments to W registers. WZR reads zero.
    regs = {i: z.ZeroExt(32-v.size(), v) for i, v in enumerate(args)}
    regs[31] = z.BitVecVal(0, 32)
    hi = None
    for ins in code:
        d, n, m, shift = ins & 31, (ins >> 5) & 31, (ins >> 16) & 31, (ins >> 10) & 63
        if ins == 0xd65f03c0:
            return regs[0]
        require(d <= 17, 'unsupported register write')
        op = ins & 0xffe00000
        if op in (0x2a000000, 0x4a000000, 0x0a000000, 0x0b000000, 0x4b000000, 0x6b000000):
            require(shift < 32, 'invalid W shift')
            a, b = regs[n], regs[m] << shift
            if op == 0x6b000000:  # SUBS sets HI exactly for unsigned greater-than.
                hi = z.UGT(a, b)
            regs[d] = {0x2a000000: a | b, 0x4a000000: a ^ b, 0x0a000000: a & b,
                       0x0b000000: a+b, 0x4b000000: a-b, 0x6b000000: a-b}[op]
        elif ins & 0xffe0fc00 == 0x1a808000 and hi is not None:
            regs[d] = z.If(hi, regs[n], regs[m])
        elif ins & 0xffc00000 == 0x52800000:  # MOVZ
            regs[d] = z.BitVecVal(((ins >> 5) & 65535) << (16*((ins >> 21) & 1)), 32)
        else:
            raise ValueError(f'unsupported A64 word {ins:08x}')
    raise ValueError('missing RET')


def contract_result(source, fn, args):
    """Read one total polynomial postcondition. Bound every intermediate exactly."""
    import ast
    import re

    decl = re.fullmatch(
        r'\s*#\[total\]\s*pub\s+fn\s+([A-Za-z_]\w*)\s*\(([^()]*)\)\s*->\s*(u\d+)\s*'
        r'ensures\s*\{\s*result\s*≡\s*([A-Za-z0-9_+*()\s]+)\}\s*\{[^{}]*\}\s*',
        source, re.ASCII)
    require(decl and decl[1] == fn.name.split('::')[-1] and decl[3] == fn.result,
            'expected a single total function with an unsigned polynomial contract')
    params = decl[2].split(',') if decl[2].strip() else []
    require(len(params) == len(args), 'contract arity')
    variables = {}
    for param, arg, ty in zip(params, args, fn.params):
        item = re.fullmatch(r'\s*([A-Za-z_]\w*)\s*:\s*(u\d+)\s*', param, re.ASCII)
        require(item and item[2] == ty and item[1] not in variables and item[1] != 'result',
                'unsupported contract parameter')
        variables[item[1]] = arg

    def polynomial(node):
        if isinstance(node, ast.Name) and node.id in variables:
            return variables[node.id]
        if isinstance(node, ast.Constant) and type(node.value) is int:
            width = max(1, node.value.bit_length())
            require(width <= 256, 'contract literal too large')
            return z.BitVecVal(node.value, width)
        if isinstance(node, ast.BinOp) and isinstance(node.op, (ast.Add, ast.Mult)):
            a, b = polynomial(node.left), polynomial(node.right)
            add = isinstance(node.op, ast.Add)
            width = max(a.size(), b.size())+1 if add else a.size()+b.size()
            require(width <= 256, 'contract expression too large')
            a, b = z.ZeroExt(width-a.size(), a), z.ZeroExt(width-b.size(), b)
            return a+b if add else a*b
        raise ValueError('unsupported postcondition expression')

    expr = ' '.join(decl[4].split())
    require(not re.search(r'\b0[xXoObB]|\d_', expr), 'expected decimal integers')
    try:
        return polynomial(ast.parse(expr, mode='eval').body)
    except SyntaxError as error:
        raise ValueError('unsupported contract syntax') from error


def check(fn, code, source=None):
    require(len(fn.params) <= 8, 'stack parameters unsupported')
    args = [z.BitVec(f'arg{i}', WIDTH[t]) for i, t in enumerate(fn.params)]
    result, faults = mir_result(fn, args)
    actual = arm_result(code, args)
    if source is not None:
        expected = contract_result(source, fn, args)
        width = max(actual.size(), expected.size())
        faults.append(z.ZeroExt(width-actual.size(), actual) !=
                      z.ZeroExt(width-expected.size(), expected))
    solver = z.Solver()
    solver.set(timeout=30000)
    solver.add(z.Or(*faults, actual != z.ZeroExt(32-result.size(), result)))
    verdict = solver.check()
    if verdict == z.sat:
        raise ValueError(f'counterexample to total equivalence {solver.model()}')
    require(verdict == z.unsat, 'inconclusive solver result')


def verify(mir, library):
    report = json.loads(Path(str(library)+'.json').read_text())
    data = mir.read_bytes()
    require(report['mir_sha256'] == hashlib.sha256(data).hexdigest() and
            report['binary_sha256'] == hashlib.sha256(library.read_bytes()).hexdigest(),
            'MIR or binary changed since build')
    module = Module(data)
    fn = module[module.select(report['entry'])]
    code = words(library)
    check(fn, code)
    print(fn.name, 'UNSAT for MIR faults or return mismatch across all inputs')
    return fn, code


if __name__ == '__main__':
    verify(*map(Path, sys.argv[1:]))
