"""Direct LLVM lowering for the pinned Bob MIR. No source-level fallback."""
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

from backend import require
from rtm import decode

MIR_SHA = '2df0bb2a3925ab24533fb3bc05b6806219ab83f8c41d0ef66cacc02f12bb14ca'
THEOREM_SHA = '0849990985e224ee27b90f0e2437c8b95652dbe56688377818d428ced5d2e9d1'
SOURCE_SHA = '7dec759af4df9a3346fc1c6e79d62a49c5458e0cafd6e0fac73f6f88ca4b9f56'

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


def irtype(fn, t):
    if t.startswith('t'):
        term = fn.terms[int(t[1:])]
        if term[0] == 'array':
            return '[3 x i32]'
        require(term[0] == 'named', 'unsupported term')
        return NAMED[term[1]]
    return {'u64':'i64', 'usize':'i64', 'u32':'i32', 'unit':'i8',
            'ptr':'ptr', 'raw':'ptr', 'bool':'i1'}[t]


class Lower:
    def __init__(self, fn, functions):
        self.fn = fn
        self.functions = functions
        self.types = [irtype(fn, t) for t in fn.params + fn.variables]
        self.lines = []
        self.labels = []
        self.counter = 0
        self.allocas = []
        self.dependencies = set()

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
        for kind, index in path:
            it, i = self.get(index)
            require(it == 'i64', 'bad index')
            if kind == 'element':
                require(t == '[3 x i32]', 'expected triangle')
                self.guard(self.instr(f'icmp ult i64 {i}, 3'))
                t = 'i32'
            else:
                require(kind == 'further' and t == 'i64', 'bad slice projection')
                # The preceding two strict subtractions implement the slice check.
            p = self.instr(f'getelementptr {t}, ptr {p}, i64 {i}')
        return t, p

    def value(self, dest, rv):
        target = self.types[dest]
        match rv:
            case ('copy', op):
                return self.get(op)
            case ('cast', 4, 'u32', 'u64', op):
                return 'i64', self.instr(f'zext i32 {self.get(op)[1]} to i64')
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
                idx = field if t == '%slice' else 1
                return target, self.instr(f'extractvalue {t} {x}, {idx}')
            case ('binary', opcode, mode, ty, lhs, rhs):
                t, a = self.get(lhs)
                u, b = self.get(rhs)
                require(t == u == irtype(self.fn, ty), 'binary types')
                if opcode in (21, 23, 26):
                    pred = {21:'eq', 23:'ult', 26:'uge'}[opcode]
                    return 'i1', self.instr(f'icmp {pred} {t} {a}, {b}')
                require(mode == 0 and t == 'i64', 'expected checked u64 operation')
                if opcode in (3, 4):
                    self.guard(self.instr(f'icmp ne i64 {b}, 0'))
                    op = 'udiv' if opcode == 3 else 'urem'
                    return t, self.instr(f'{op} i64 {a}, {b}')
                op = {0:'uadd', 1:'usub', 2:'umul'}[opcode]
                pair = '{i64, i1}'
                r = self.instr(f'call {pair} @llvm.{op}.with.overflow.i64(i64 {a}, i64 {b})')
                overflow = self.instr(f'extractvalue {pair} {r}, 1')
                self.guard(self.instr(f'xor i1 {overflow}, true'))
                return t, self.instr(f'extractvalue {pair} {r}, 0')
        raise ValueError(f'unsupported MIR rvalue {rv}')

    def call(self, dest, key, args):
        actual = [self.get(arg) for arg in args]
        if key in self.functions:
            self.dependencies.add(key)
            callee = self.functions[key]
            require([irtype(callee, p) for p in callee.params] == [t for t, _ in actual],
                    'bad kernel call')
            name = callee.name.split('::')[-1]
        else:
            name = RUNTIME[key]
            if name == 'new':
                # Reserve the known output size for this pinned edge producer.
                require(self.fn.name == 'kernel::edges', 'unbounded vector')
                actual = [('%slice', '%a0')]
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
                case ('call', dest, key, _, args):
                    self.call(dest, key, args)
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
        name = self.fn.name.split('::')[-1]
        head = f'define internal {irtype(self.fn, self.fn.result)} @{name}({", ".join(params)}) {{'
        return '\n'.join([head, 'entry:', *self.allocas, *self.lines, '}'])


def generate(data):
    functions = decode(data)
    pending = [k for k, f in functions.items() if f.name == 'kernel::is_closed']
    code = {}
    while pending:
        key = pending.pop()
        if key not in code:
            lower = Lower(functions[key], functions)
            code[key] = lower.lower()
            pending.extend(sorted(lower.dependencies))
    require(len(code) == 6, 'unexpected call graph')
    return '\n\n'.join(code.values())


def digest(data):
    return hashlib.sha256(data).hexdigest()


def build(source, out, level, mir=None, theorem=None):
    here = Path(__file__).resolve().parent
    inputs = [p.resolve() for p in (source, mir, theorem) if p]
    require(all(Path(str(out)+suffix).resolve() not in inputs
                for suffix in ('', '.ll', '.json', '.s')), 'output conflicts with input')
    if source:
        require(digest(source.read_bytes()) == SOURCE_SHA,
                'source differs from the official MIR fixture; no source fallback')
    mir = mir or here/'fixtures/bob/kernel.rtm'
    data = mir.read_bytes()
    require(digest(data) == MIR_SHA, 'unsupported or changed official MIR')
    report = dict(source_sha256=SOURCE_SHA, source_checked=bool(source),
                  mir_sha256=MIR_SHA, backend='official binary MIR to LLVM',
                  entry='is_closed', optimization=level, verified=False,
                  theorem_table_matched=False)
    if theorem:
        artifact = theorem.read_bytes()
        require(digest(artifact) == THEOREM_SHA, 'unrecognized theorem artifact')
        # The crate header, declarations, foreign list and checksum are not functions.
        table = data[58:-10]
        require(artifact.count(table) == 1, 'missing or ambiguous MIR in theorem')
        report.update(theorem_table_matched=True, theorem_sha256=THEOREM_SHA,
                      table_offset=artifact.index(table), table_bytes=len(table))
    runtime = (here/'rtm_runtime.ll').read_text()
    module = runtime + '\n' + generate(data) + '\n'
    with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
        work = Path(tmp)
        (work/'module.ll').write_text(module)
        flags = ['clang', '-arch', 'arm64', '-Wno-override-module', '-O'+level]
        subprocess.run([*flags, '-S', 'module.ll', '-o', 'module.s'], cwd=work, check=True)
        subprocess.run([*flags, '-dynamiclib', 'module.s', '-Wl,-install_name,@rpath/'+out.name,
                        '-o', 'module'], cwd=work, check=True)
        report.update(binary_sha256=digest((work/'module').read_bytes()),
                      llvm_sha256=digest(module.encode()), runtime_sha256=digest(runtime.encode()))
        (work/'module.json').write_text(json.dumps(report, indent=2)+'\n')
        for suffix in ('.ll', '.s', '.json', ''):
            (work/('module'+suffix)).replace(Path(str(out)+suffix))
    print('Official MIR:', mir, '->', out)
    print('MIR matches supplied theorem:', report['theorem_table_matched'])
