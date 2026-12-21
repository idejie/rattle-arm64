"""Symbolic checks of the linked M5 ARM64 closure loops, with explicit cut points.

Trust otool, the instruction model below, the Darwin ABI, readable non-overlapping
buffers, successful allocation and a sort returning an ordered permutation.
This is not an AnTT verdict. Reject unrecognized code rather than skipping it.
"""
import copy
from arm_cfg import Image, closure, require
from pathlib import Path
import sys

import z3 as z


def disassemble(path):
    return closure(Image(path))


checks = 0


def prove(name, hypotheses, claim, negative=False):
    global checks
    solver = z.Solver()
    solver.set(timeout=15000)
    solver.add(*hypotheses, z.Not(claim))
    result = solver.check()
    if result != (z.sat if negative else z.unsat):
        raise ValueError(f'{name}: {result}')
    checks += 1


def bv(x):
    return z.BitVecVal(x, 64)


class State:
    """Symbolic unsigned AArch64 subset. Branch predicates use the last comparison."""
    def __init__(self, regs, reads=()):
        self.reg = dict(regs, xzr=bv(0))
        self.reads = iter(reads)
        self.stores = []
        self.loads = []
        self.branches = []
        self.flags = {}

    def get(self, x):
        if x.startswith('#'):
            return bv(int(x[1:], 0))
        return self.reg['x'+x[1:]]

    def run(self, code, start, end):
        # Model the fall-through segment. Branch outcomes are checked separately.
        for pc in range(start, end, 4):
            op, text = code[pc]
            require(op in ('ldr', 'ldp', 'str', 'stur', 'cbz', 'cbnz', 'tbnz', 'b',
                           'cmp', 'subs', 'ccmp', 'cset', 'mov', 'movk', 'cinc', 'csel',
                           'csinc', 'sub', 'add', 'eor', 'orr', 'lsl', 'lsr', 'ror')
                    or op.startswith('b.'), f'unsupported instruction {op}')
            args = text.split(', ')
            dest = args[0]
            if op in ('ldr', 'ldp', 'str', 'stur'):
                regs, mem = text.split(', [')
                parts = mem[:-1].split(', ')
                addr = self.get(parts[0])
                if len(parts) > 1:
                    shift = int(parts[2].split('#')[1]) if len(parts) == 3 else 0
                    addr = addr + (self.get(parts[1]) << shift)
                for reg in regs.split(', '):
                    width = 4 if reg.startswith('w') else 8
                    if op in ('str','stur'):
                        self.stores.append((addr, self.get(reg)))
                    else:
                        self.loads.append(addr)
                        value = next(self.reads)
                        self.reg['x'+reg[1:]] = z.ZeroExt(64-value.size(), value)
                        require(value.size() == width*8, 'wrong load width')
                    addr = addr + width
                continue
            if op.startswith('b.') or op in ('cbz', 'cbnz', 'tbnz', 'b'):
                if op == 'b':
                    cond = z.BoolVal(True)
                elif op == 'tbnz':
                    require(args[1] == '#0x0', 'unknown bit')
                    cond = self.get(dest) & 1 != 0
                elif op in ('cbz', 'cbnz'):
                    cond = (self.get(dest) == 0) if op == 'cbz' else (self.get(dest) != 0)
                else:
                    cond = self.flags[op[2:]]
                self.branches.append((int(args[-1], 16), cond))
                continue
            if op in ('cmp', 'subs', 'ccmp'):
                a, b = map(self.get, args[1:] if op == 'subs' else args[:2])
                if op == 'ccmp':
                    if args[2:] == ['#0x2', 'eq']:
                        # NZCV=0010 sets carry, so LO is false on the fallback.
                        self.flags = {'lo':z.And(self.flags['eq'], z.ULT(a,b))}
                        continue
                    require(args[2:] == ['#0x4', 'eq'], 'unexpected conditional compare')
                    eq = z.Or(z.Not(self.flags['eq']), a == b)
                    self.flags = {'eq':eq, 'ne':z.Not(eq)}
                else:
                    self.flags = {'eq':a == b, 'ne':a != b, 'hs':z.UGE(a,b),
                                  'hi':z.UGT(a,b), 'lo':z.ULT(a,b), 'ls':z.ULE(a,b)}
                if op != 'subs':
                    continue
            if op == 'cset':
                value = z.If(self.flags[args[1]], bv(1), bv(0))
            else:
                a = self.get(args[1])
                if op == 'mov':
                    value = a
                elif op == 'movk':
                    require(args[2] == 'lsl #48', 'bad movk')
                    value = (self.get(dest) & ((1<<48)-1)) | (a << 48)
                elif op == 'cinc':
                    value = z.If(self.flags[args[2]], a+1, a)
                elif op in ('csel','csinc'):
                    b = self.get(args[2])
                    value = z.If(self.flags[args[3]], a, b + int(op == "csinc"))
                else:
                    b = self.get(args[2])
                    if len(args) == 4:
                        require(args[3].startswith('lsl #'), 'bad shift')
                        b = b << int(args[3].split('#')[1])
                    value = {'sub':lambda:a-b, 'subs':lambda:a-b, 'add':lambda:a+b,
                             'eor':lambda:a^b, 'orr':lambda:a|b, 'lsl':lambda:a<<b,
                             'lsr':lambda:z.LShR(a,b), 'ror':lambda:z.RotateRight(a,b)}[op]()
            if dest.startswith('w'):
                value = z.ZeroExt(32, z.Extract(31,0,value))
            self.reg['x'+dest[1:]] = value
        return self

    def outcomes(self, expected):
        require([dest for dest,_ in self.branches] == [dest for dest,_ in expected],
                f'unexpected branch targets {self.branches}')
        return z.And(*[cond == want for (_,cond), (_,want) in zip(self.branches, expected)])


def check(code):
    global checks
    checks = 0
    p, q, n, i, size, a, b, key = z.BitVecs('p q n i size a b key', 64)
    x, y, w, count = z.BitVecs('x y w count', 32)
    cap = (2**63-1)//24
    bounds = [z.ULE(n, cap)]
    at = code.at
    s = State(dict(x0=p,x1=n)).run(code,at['gate'],at['rows'])
    prove('input gate', [], z.And(s.outcomes([(at['trap'],z.UGT(n,cap)), (at['trap'],z.And(p==0,n!=0))]),
                                s.reg['x9']==p, s.reg['x12']==n, s.reg['x8']==12))
    s = State(dict(x12=n,x8=bv(12),x9=p,x2=z.ZeroExt(32,count)), [x,y,w])
    s.run(code,at['rows'],at['early'])
    prove('range check', [n!=0], z.And(
        s.outcomes([(at['alloc'],n==0),(at['early'],z.UGE(x,count)),(at['early'],z.UGE(y,count)),(at['rows'],z.ULT(w,count))]),
        s.reg['x9']==p+12,s.reg['x12']==n-1,*[addr==p+4*k for k,addr in enumerate(s.loads)]))
    prove('empty range', [n==0], s.branches[0][1])
    s = State(dict(x0=p,x1=n)).run(code,at['alloc'],at['malloc'])
    prove('allocation', bounds, z.And(s.reg['x20']==3*n, s.reg['x21']==p,
          s.reg['x22']==n,s.reg['x0']==z.If(n==0,bv(1),24*n)))
    s = State(dict(x0=q,x22=n,x21=p)).run(code,at['init'],at['edges'])
    prove('edge initialization', [], z.And(s.outcomes([(at['trap'],q==0),(at['empty'],n==0)]),
          s.reg['x19']==q,s.reg['x8']==n,s.reg['x12']==0,s.reg['x9']==q+8,s.reg['x10']==p))
    s = State(dict(x12=3*i,x8=n-i,x9=q+24*i+8,x10=p,x20=3*n,x19=q), [x,y,w,x])
    s.run(code,at['edges'],at['args'])
    require(len(s.loads) == 4 and len(s.stores) == 3, 'bad edge access count')
    prove('edge loop', bounds+[z.ULT(i,n)], z.And(
        s.outcomes([(at['trap'],False)]*3+[(at['edges'],i+1!=n)]),
        s.reg['x8']==n-i-1,s.reg['x12']==3*(i+1),s.reg['x9']==q+24*(i+1)+8,
        s.reg['x11']==3*i,
        *[addr==p+12*i+off for addr,off in zip(s.loads,[0,4,8,0])],
        *[z.And(addr==q+24*i+8*k, v==expected) for k,((addr,v),expected) in enumerate(
            zip(s.stores,[z.Concat(x,y),z.Concat(y,w),z.Concat(w,x)]))]))
    s.run(code,at['args'],at['sort'])
    prove('sort arguments', bounds+[i+1==n,n!=0], z.And(s.reg['x0']==q,s.reg['x1']==3*n))
    s = State(dict(x19=q)).run(code,at['empty'],at['empty_call'])
    prove('empty sort', [], z.And(s.reg['x0']==q,s.reg['x1']==0))
    s = State(dict(x20=3*n)).run(code,at['continuation'],at['empty'])
    prove('nonempty sort continuation', bounds+[n!=0],
          s.outcomes([(at['adjacent'],True), (at['accept'],True)]))
    s = State(dict(x20=bv(0))).run(code,at['empty_return'],at['adjacent'])
    prove('empty success', [], s.outcomes([(at['accept'],True)]))
    s = State(dict(x20=n,x19=q)).run(code,at['adjacent'],at['pairs'])
    prove('adjacent initialization', [], z.And(s.reg['x8']==n-1,s.reg['x9']==q+8))
    s = State(dict(x9=q+8*i,x8=n-i),[a,b]).run(code,at['pairs'],at['lookup'])
    prove('adjacent duplicate rejection', [i!=0,z.ULT(i,n)], z.And(
        s.loads[0]==q+8*(i-1),s.loads[1]==q+8*i,
        s.outcomes([(at['reject'],a==b),(at['pairs'],i+1!=n),(at['reverse'],True)]),
        s.reg['x9']==q+8*(i+1),s.reg['x8']==n-i-1))
    prove('reverse scan starts at zero', [i+1==n],s.reg['x8']==0)
    s = State(dict(x19=q,x8=i),[a]).run(code,at['reverse'],at['reject'])
    reverse = z.Concat(z.Extract(31,0,a), z.Extract(63,32,a))
    prove('reverse and self-loop test', [], z.And(s.loads[0]==q+8*i,
          s.reg['x9']==reverse, s.outcomes([(at['lookup'],a!=reverse)])))
    wrong = copy.copy(code)
    wrong[code.unique('ror')] = ('ror','x9, x10, #0x1f')
    bad = State(dict(x19=q,x8=i),[a]).run(wrong,at['reverse'],at['reject'])
    prove('wrong rotation', [], bad.reg['x9']==reverse, negative=True)
    s = State(dict(x20=n)).run(code,at['lookup'],at['search'])
    prove('search initialization', [], z.And(s.reg['x10']==0,s.reg['x11']==n))
    s = State(dict(x10=i,x11=size,x19=q,x9=key),[a]).run(code,at['search'],at['found'])
    half = z.LShR(size,1)
    mid = i+half
    prove('search transition', [z.UGT(size,1)], z.And(s.loads[0]==q+8*mid,
        s.reg['x10']==z.If(z.ULE(a,key),mid,i),s.reg['x11']==size-half,
        s.outcomes([(at['search'],size-half!=1)])))
    s = State(dict(x10=i,x19=q,x20=n,x9=key,x8=b),[a,a]).run(code,at['found'],at['reverse'])
    prove('missing reverse rejects', [], z.And(s.loads[0]==q+8*i,s.branches[0][1]==(a!=key)))
    prove('matching reverse advances', [a==key,z.ULT(i,n),z.ULT(b,n)], z.And(
          s.loads[1]==q+8*i,s.reg['x8']==b+1,
          s.outcomes([(at['reject'],False),(at['trap'],False),(at['reject'],False),(at['accept'],b+1==n)])))
    early = State({}).run(code,at['early'],at['early_end'])
    reject = State({}).run(code,at['reject'],at['accept'])
    accept = State({}).run(code,at['accept'],at['release'])
    prove('rejection and success values', [], z.And(early.reg['x0']==0,
          reject.reg['x20']==0,reject.outcomes([(at['release'],True)]),accept.reg['x20']==1))
    free = State(dict(x19=q, x20=b)).run(code,at['release'],at['free'])
    require(not free.branches, 'unexpected cleanup branch')
    free_arg = free.reg['x0']
    free = State(dict(x20=b)).run(code,at['returned'],at['restore'])
    prove('return after free', [], z.And(free_arg==q, free.reg['x0']==b))
    print(checks, 'ARM64 transition queries passed, including one negative control')


if __name__ == '__main__':
    check(disassemble(Path(sys.argv[1])))
