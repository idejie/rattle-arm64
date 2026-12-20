"""Direct LLVM lowering of checked, monomorphic binary MIR."""
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

from backend import require
from rtm import Module, VERSION

# Item IDs in wire byte order. Representations are private to this module.
NAMED = {
    '4e9923d1568c11b1': '%slice', '1569d7118f185eb5': '%slice',
    'b7fe3cb7efab7de0': '%vec', 'ceff24071d1c13f6': '%slice',
    '53bc45afda58f5f5': '%option', '3b2004209fd6de04': '%result',
}
RUNTIME = {
    '82540b64fda2b836': 'new', '345a929069dc88c7': 'push',
    '872d843043ade5fa': 'release', '963e9b718959f7ee': 'len',
    'afa7848aa898c4f7': 'borrow', '003773d3cf134973': 'borrow',
    '0c8cbbc2634ffa2c': 'iter', '3f281577a3606d79': 'next',
    'fb58586dc1eaf467': 'end_iter', '2246097e2501dc46': 'search',
    '38e1e12ba7a3897a': 'sort',
}


SCALARS = {'u64':'i64', 'usize':'i64', 'u32':'i32', 'u16':'i16', 'u8':'i8',
           'unit':'i8', 'ptr':'ptr', 'raw':'ptr', 'bool':'i1'}
UNSIGNED = {'u8','u16','u32','u64','usize'}


def layout(fn, t):
    """Natural LLVM layout for scalar and arbitrarily nested fixed arrays."""
    if t in UNSIGNED:
        return SCALARS[t], int(SCALARS[t][1:])//8, 1
    require(t.startswith('t'), f'unsupported array element {t}')
    term = fn.terms[int(t[1:])]
    if term[0] == 'array':
        elem = 't'+str(term[1])
        length = fn.terms[term[2]]
        require(length[0] == 'const', 'expected static array length')
        n = length[1]
    elif term[0] == 'fixed':
        _, elem, n = term
    else:
        require(isinstance(term,str) and term in UNSIGNED, f'unsupported element {term}')
        return layout(fn, term)
    ty, size, count = layout(fn, elem)
    require(n > 0 and size*n <= 2**63-1, 'invalid array size')
    return f'[{n} x {ty}]', size*n, count*n


def irtype(fn, t):
    if not t.startswith('t'):
        require(t in SCALARS, f'unsupported scalar {t}')
        return SCALARS[t]
    term = fn.terms[int(t[1:])]
    if isinstance(term, str):
        return irtype(fn, term)
    if term[0] in ('array','fixed'):
        return layout(fn, t)[0]
    require(term[0] == 'named' and term[1] in NAMED, f'unsupported MIR type {term}')
    kind = NAMED[term[1]]
    args = [fn.terms[i] for i in term[2]]
    if kind == '%vec':
        require(args[0] == 'u64', 'vector runtime currently requires u64')
    if kind == '%result':
        require(args == ['usize','usize'], 'unsupported Result layout')
    if kind == '%option':
        require(args == ['ptr'], 'unsupported Option layout')
    return kind


def slice_layout(fn, t):
    require(irtype(fn, t) == '%slice', 'expected slice')
    return layout(fn, 't'+str(fn.terms[int(t[1:])][2][0]))


def checked_type(fn, t):
    if irtype(fn,t) == '%slice':
        return (fn.terms[int(t[1:])][1], slice_layout(fn,t))
    return t if t in SCALARS else irtype(fn,t)


def collector_rate(fn, functions):
    """Count pushes per input row in a single, non-escaping iterator loop."""
    def flatten(body):
        for stmt in body:
            if stmt[0] in ('storage', 'block'):
                yield from flatten(stmt[-1])
            else:
                yield stmt

    if not fn.params or irtype(fn, fn.params[0]) != '%slice':
        return 0
    # Restrict this optimization to typed MIR with fresh local storage.
    # Ignore block boundaries only when looking for the unique loop.
    statements = list(flatten(fn.body))
    match statements:
        case [('call', vec, new, _, []), ('store', (vp, _, []), src),
              ('call', it, iter_id, _, [0]), ('store', (ip, _, []), initial),
              ('loop', loop), *tail] if (vec == src and it == initial and vp != ip
                  and RUNTIME.get(new) == 'new' and RUNTIME.get(iter_id) == 'iter'):
            pass
        case _:
            return 0
    match loop:
        case [('set', p, ('addr', (base, _, []))), ('call', item, step, _, [arg]),
              ('set', tag, ('variant', value)),
              ('switch', test, [([1], work), ([0], [('exit', 1)])], [('unreachable',)])] if (
                  base == ip and p == arg and RUNTIME.get(step) == 'next'
                  and item == value and tag == test):
            pass
        case _:
            return 0
    pushes = 0
    previous = (None,)
    for stmt in work:
        if stmt[0] not in ('set', 'call') or stmt[1] in (vp, ip):
            return 0
        if stmt[0] == 'call':
            key = stmt[2]
            if key in functions and all(t in UNSIGNED for t in functions[key].params):
                continue
            if RUNTIME.get(key) != 'push' or previous[0] != 'set' or previous[1] != stmt[4][0]:
                return 0
            match previous[2]:
                case ('addr', (buffer, _, [])) if buffer == vp:
                    pushes += 1
                case _:
                    return 0
        previous = stmt
    if any(s[0] not in ('set', 'exit', 'return') and
           not (s[0] == 'call' and RUNTIME.get(s[2]) == 'end_iter') for s in tail):
        return 0
    return pushes


class Lower:
    def __init__(self, key, functions):
        self.key = key
        fn = functions[key]
        self.fn = fn
        self.functions = functions
        self.types = [irtype(fn, t) for t in fn.params + fn.variables]
        self.lines = []
        self.labels = []
        self.counter = 0
        self.allocas = []
        self.dependencies = set()
        self.rate = collector_rate(fn, functions)

    def fresh(self):
        self.counter += 1
        return 'v'+str(self.counter)

    def emit(self, line):
        self.lines.append('  '+line)

    def instr(self, code):
        name = '%'+self.fresh()
        self.emit(f'{name} = {code}')
        return name

    def label(self, dest):
        self.lines.append(dest+':')

    def branch(self, dest):
        self.emit(f'br label %{dest}')

    def guard(self, cond):
        ok = self.fresh()
        self.emit(f'br i1 {cond}, label %{ok}, label %trap')
        self.label(ok)

    def get(self, op):
        if isinstance(op, tuple):
            return irtype(self.fn, op[0]), str(op[1])
        t = self.types[op]
        return t, self.instr(f'load {t}, ptr %s{op}')

    def put(self, n, value):
        t, x = value
        require(t == self.types[n], f'local {n}: {t} vs {self.types[n]}')
        self.emit(f'store {t} {x}, ptr %s{n}')

    def place(self, place):
        op, typ, path = place
        ty, p = self.get(op)
        require(ty == 'ptr', 'expected pointer')
        t = irtype(self.fn, typ)
        for projection in path:
            require(len(projection) == 2, 'field projection unsupported')
            kind, index = projection
            it, i = self.get(index)
            require(it == 'i64', 'bad index')
            if kind == 'element':
                require(t.startswith('['), 'expected array')
                length, t = t[1:-1].split(' x ', 1)
                self.guard(self.instr(f'icmp ult i64 {i}, {length}'))
            else:
                require(kind == 'further' and (t.startswith('[') or t in ('i8','i16','i32','i64')), 'bad slice projection')
                # The preceding two strict subtractions implement the slice check.
            p = self.instr(f'getelementptr {t}, ptr {p}, i64 {i}')
        return t, p

    def value(self, dest, rv):
        target = self.types[dest]
        match rv:
            case ('copy', op):
                return self.get(op)
            case ('cast', 4 | 5, src, dst, op) if src in UNSIGNED and dst in UNSIGNED:
                t, x = self.get(op)
                require(t == SCALARS[src] and target == SCALARS[dst], 'cast type')
                if t == target:
                    return t, x
                if int(t[1:]) < int(target[1:]):
                    return target, self.instr(f'zext {t} {x} to {target}')
                if rv[1] == 4:
                    limit = 1 << int(target[1:])
                    self.guard(self.instr(f'icmp ult {t} {x}, {limit}'))
                return target, self.instr(f'trunc {t} {x} to {target}')
            case ('unary', 1, 'bool', op):
                return 'i1', self.instr(f'xor i1 {self.get(op)[1]}, true')
            case ('load' | 'addr' as kind, place):
                t, p = self.place(place)
                if kind == 'addr':
                    return 'ptr', p
                return t, self.instr(f'load {t}, ptr {p}')
            case ('construct', _, 0, args):
                x = 'poison'
                for i, op in enumerate(args):
                    t, a = self.get(op)
                    x = self.instr(f'insertvalue {target} {x}, {t} {a}, {i}')
                return target, x
            case ('variant', op):
                t, x = self.get(op)
                return 'i32', self.instr(f'extractvalue {t} {x}, 0')
            case ('extract', op, variant, field):
                t, x = self.get(op)
                require(t in ('%slice', '%result', '%option') or t.startswith('['), 'extract type')
                idx = 1 if t in ('%result', '%option') else field
                return target, self.instr(f'extractvalue {t} {x}, {idx}')
            case ('binary', opcode, mode, ty, lhs, rhs):
                t, a = self.get(lhs)
                u, b = self.get(rhs)
                require(t == u == irtype(self.fn, ty), 'binary types')
                require(ty in UNSIGNED or (ty == 'bool' and opcode in (21,22)), 'unsupported operands')
                if 21 <= opcode <= 26:
                    pred = ('eq','ne','ult','ule','ugt','uge')[opcode-21]
                    return 'i1', self.instr(f'icmp {pred} {t} {a}, {b}')
                if opcode in (10,11,12):
                    op = {10:'and',11:'or',12:'xor'}[opcode]
                    return t, self.instr(f'{op} {t} {a}, {b}')
                require(mode == 0 and opcode <= 4, 'unsupported arithmetic')
                if opcode in (3, 4):
                    self.guard(self.instr(f'icmp ne {t} {b}, 0'))
                    op = 'udiv' if opcode == 3 else 'urem'
                    return t, self.instr(f'{op} {t} {a}, {b}')
                op = {0:'uadd', 1:'usub', 2:'umul'}[opcode]
                pair = '{'+t+', i1}'
                r = self.instr(f'call {pair} @llvm.{op}.with.overflow.{t}({t} {a}, {t} {b})')
                overflow = self.instr(f'extractvalue {pair} {r}, 1')
                self.guard(self.instr(f'xor i1 {overflow}, true'))
                return t, self.instr(f'extractvalue {pair} {r}, 0')
        raise ValueError(f'unsupported MIR rvalue {rv}')

    def call(self, dest, key, generics, args):
        actual = [self.get(arg) for arg in args]
        if key in self.functions:
            self.dependencies.add(key)
            callee = self.functions[key]
            locals_ = self.fn.params + self.fn.variables
            actual_types = [a[0] if isinstance(a,tuple) else locals_[a] for a in args]
            require(not generics and
                    [checked_type(callee, p) for p in callee.params] ==
                    [checked_type(self.fn, p) for p in actual_types] and
                    checked_type(callee,callee.result) == checked_type(self.fn,locals_[dest]),
                    'invalid direct call signature')
            name = 'fn_' + key
        else:
            require(key in RUNTIME, f'unsupported external call {key}')
            name = RUNTIME[key]
            signatures = {
                'new': ('%vec', []), 'push': ('i8', ['ptr', 'i64']),
                'release': ('i8', ['ptr']), 'len': ('i64', ['ptr']),
                'borrow': ('%slice', ['ptr']), 'iter': ('%slice', ['%slice']),
                'next': ('%option', ['ptr']), 'end_iter': ('i8', ['ptr']),
                'sort': ('i8', ['%slice']), 'search': ('%result', ['%slice', 'ptr']),
            }
            require((self.types[dest], [t for t, _ in actual]) == signatures[name],
                    f'invalid runtime signature for {name}')
            if name == 'new':
                capacity = '0'
                if self.rate:
                    count = self.rate
                    rows = self.instr('extractvalue %slice %a0, 1')
                    self.guard(self.instr(f'icmp ule i64 {rows}, {(2**63-1)//(count*8)}'))
                    capacity = self.instr(f'mul i64 {rows}, {count}')
                actual = [('i64', capacity)]
            elif name == 'next':
                _, stride, _ = layout(self.fn, 't'+str(generics[0]))
                actual.append(('i64', str(stride)))
            elif name in ('sort', 'search', 'push', 'borrow', 'len', 'release'):
                require(self.fn.terms[generics[0]] == 'u64', f'{name} requires u64 elements')
                if name == 'push' and self.rate:
                    name = 'push_reserved'
            elif name == 'iter':
                self.put(dest, actual[0])
                return
            elif name == 'end_iter':
                self.put(dest, ('i8', '0'))
                return
        args = ', '.join(t+' '+x for t, x in actual)
        ty = self.types[dest]
        self.put(dest, (ty, self.instr(f'call {ty} @{name}({args})')))

    def body(self, statements):
        for stmt in statements:
            match stmt:
                case ('set', dest, value):
                    self.put(dest, self.value(dest, value))
                case ('store', place, op):
                    t, p = self.place(place)
                    u, x = self.get(op)
                    require(t == u, 'store type')
                    self.emit(f'store {t} {x}, ptr {p}')
                case ('storage', local, ty, body):
                    name = '%'+self.fresh()
                    self.allocas.append(f'  {name} = alloca {irtype(self.fn, ty)}')
                    self.put(local, ('ptr', name))
                    self.body(body)
                case ('call', dest, key, generics, args):
                    self.call(dest, key, generics, args)
                case ('loop' | 'block' as kind, body):
                    label = self.fresh()
                    if kind == 'loop':
                        self.branch(label)
                        self.label(label)
                    self.labels.append(label)
                    self.body(body)
                    self.labels.pop()
                    self.branch(label)
                    self.label(self.fresh() if kind == 'loop' else label)
                case ('if', op, yes, no):
                    a, b, join = self.fresh(), self.fresh(), self.fresh()
                    self.emit(f'br i1 {self.get(op)[1]}, label %{a}, label %{b}')
                    for label, body in [(a, yes), (b, no)]:
                        self.label(label)
                        self.body(body)
                        self.branch(join)
                    self.label(join)
                case ('switch', op, cases, default):
                    t, test = self.get(op)
                    join, fallback = self.fresh(), self.fresh()
                    self.emit(f'switch {t} {test}, label %{fallback} [')
                    arms = [(fallback, default)]
                    for keys, body in cases:
                        label = self.fresh()
                        arms.append((label, body))
                        for key in keys:
                            self.emit(f'{t} {key}, label %{label}')
                    self.emit(']')
                    for label, body in arms:
                        self.label(label)
                        self.body(body)
                        self.branch(join)
                    self.label(join)
                case ('exit', depth):
                    self.branch(self.labels[-1-depth])
                    self.label(self.fresh())
                case ('return', op):
                    t, x = self.get(op)
                    self.emit(f'ret {t} {x}')
                    self.label(self.fresh())
                case ('unreachable',):
                    self.branch('trap')
                    self.label(self.fresh())
                case _:
                    raise ValueError(f'unknown statement {stmt}')

    def lower(self):
        params = []
        for i, t in enumerate(self.types):
            self.allocas.append(f'  %s{i} = alloca {t}')
            if i < len(self.fn.params):
                params.append(f'{t} %a{i}')
                self.put(i, (t, f'%a{i}'))
        self.body(self.fn.body)
        self.branch('trap')
        self.label('trap')
        self.emit('call void @llvm.trap()')
        self.emit('unreachable')
        name = 'fn_' + self.key
        head = f'define internal {irtype(self.fn, self.fn.result)} @{name}({", ".join(params)}) {{'
        return '\n'.join([head, 'entry:', *self.allocas, *self.lines, '}'])


def abi(ty):
    return ('zeroext ' if ty in ('i1','i8','i16') else '') + ty


def wrapper(key, fn):
    require(fn.result in UNSIGNED | {'bool'}, 'entry requires an unsigned or Boolean result')
    params, operands, lines = [], [], []
    for i, t in enumerate(fn.params):
        ty = irtype(fn,t)
        if ty == '%slice':
            require(fn.terms[int(t[1:])][1] == '4e9923d1568c11b1', 'entry needs immutable slices')
            _, stride, count = slice_layout(fn,t)
            limit = (2**63-1)//max(stride,count*8)
            params.extend([f'ptr %data{i}', f'i64 %len{i}'])
            lines.extend([f'  %null{i} = icmp eq ptr %data{i}, null',
                          f'  %used{i} = icmp ne i64 %len{i}, 0',
                          f'  %bad{i} = and i1 %null{i}, %used{i}',
                          f'  %large{i} = icmp ugt i64 %len{i}, {limit}',
                          f'  %invalid{i} = or i1 %bad{i}, %large{i}',
                          f'  br i1 %invalid{i}, label %trap, label %ok{i}', f'ok{i}:',
                          f'  %p{i} = insertvalue %slice poison, ptr %data{i}, 0',
                          f'  %arg{i} = insertvalue %slice %p{i}, i64 %len{i}, 1'])
        else:
            require(t in UNSIGNED | {'bool'}, f'unsupported entry parameter {t}')
            attr = ' zeroext' if ty in ('i1','i8','i16') else ''
            params.append(f'{ty}{attr} %arg{i}')
        operands.append(f'{ty} %arg{i}')
    ret = irtype(fn,fn.result)
    return '\n'.join([f'define {abi(ret)} @rattle_entry({", ".join(params)}) {{',
                      *lines, f'  %value = call {ret} @fn_{key}({", ".join(operands)})',
                      f'  ret {ret} %value', 'trap:', '  call void @llvm.trap()', '  unreachable', '}'])


def generate(functions, root, runtime):
    pending = [root]
    code = {}
    while pending:
        key = pending.pop()
        if key not in code:
            lower = Lower(key, functions)
            code[key] = lower.lower()
            pending.extend(sorted(lower.dependencies))
    intrinsics = [f'declare {{i{w},i1}} @llvm.u{op}.with.overflow.i{w}(i{w},i{w})'
                  for op in ('add','sub','mul') for w in (8,16,32,64)]
    header, definitions = runtime.split('define internal', 1)
    return '\n'.join([header, *intrinsics, wrapper(root,functions[root]),
                      'define internal'+definitions, *code.values()])


def digest(data):
    return hashlib.sha256(data).hexdigest()


def build(source, out, level, mir, entry=None, theorem=None, prove_scalar=False, prove_contract=False):
    here = Path(__file__).resolve().parent
    inputs = [p.resolve() for p in (source, mir, theorem) if p]
    if source:
        inputs.append(Path(str(mir)+'.json').resolve())
    require(all(Path(str(out)+suffix).resolve() not in inputs
                for suffix in ('', '.ll', '.json', '.s')), 'output conflicts with input')
    data = mir.read_bytes()
    functions = Module(data)
    root = functions.select(entry)
    report = dict(source_checked=False, mir_sha256=digest(data), backend='official binary MIR to LLVM',
                  entry=functions.names[root], optimization=level, verified=False,
                  theorem_table_matched=False)
    artifact = theorem.read_bytes() if theorem else None
    if source:
        receipt = json.loads(Path(str(mir)+'.json').read_text())
        source_bytes = source.read_bytes()
        if prove_contract:
            require('theorem_sha256' in receipt, 'use export --auto-proof first')
        require(receipt['source_sha256'] == digest(source_bytes) and
                receipt['mir_sha256'] == digest(data), 'source or MIR differs from export receipt')
        if 'theorem_sha256' in receipt:
            require(theorem and receipt['theorem_sha256'] == digest(artifact),
                    'supply the original --theorem from this proof export')
        report.update(source_checked=True, source_sha256=receipt['source_sha256'])
    if theorem:
        require(artifact.startswith(VERSION+b'proof\n'), 'wrong theorem format')
        require(artifact.count(functions.table) == 1, 'missing or ambiguous MIR in theorem')
        report.update(theorem_table_matched=True, theorem_sha256=digest(artifact),
                      table_offset=artifact.index(functions.table), table_bytes=len(functions.table))
    runtime = (here/'rtm_runtime.ll').read_text()
    body = generate(functions, root, runtime)
    report.update(functions=[fn.name for fn in functions.functions.values()],
                  function_count=len(functions.names))
    module = body + '\n'
    with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
        work = Path(tmp)
        (work/'module.ll').write_text(module)
        flags = ['clang', '-arch', 'arm64', '-Wno-override-module', '-O'+level]
        subprocess.run([*flags, '-S', 'module.ll', '-o', 'module.s'], cwd=work, check=True)
        subprocess.run([*flags, '-dynamiclib', 'module.s', '-Wl,-install_name,@rpath/'+out.name,
                        '-o', 'module'], cwd=work, check=True)
        report.update(binary_sha256=digest((work/'module').read_bytes()),
                      llvm_sha256=digest(module.encode()), runtime_sha256=digest(runtime.encode()))
        if prove_scalar:
            from verify_scalar import check, words
            code = words(work/'module')
            check(functions[root], code, source_bytes.decode() if prove_contract else None)
            if prove_contract:
                report['contract_equivalence'] = dict(
                    result='unsat', scope='Total unsigned polynomial postcondition vs linked A64 return')
            report['scalar_equivalence'] = dict(
                result='unsat', instructions=len(code),
                scope='Unsigned MIR totality and return equality to the linked A64 entry')
        (work/'module.json').write_text(json.dumps(report, indent=2)+'\n')
        for suffix in ('.ll', '.s', '.json', ''):
            (work/('module'+suffix)).replace(Path(str(out)+suffix))
    if prove_scalar:
        print('Scalar MIR faults or linked ARM64 return mismatch: UNSAT')
    if prove_contract:
        print('Postcondition mismatch against linked ARM64 return: UNSAT')
    print('Official MIR:', mir, '->', out)
    print('MIR matches supplied theorem:', report['theorem_table_matched'])
