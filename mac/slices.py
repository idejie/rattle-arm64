"""Typed lowering of a restricted Rattle slice library to C++ and LLVM."""
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from backend import require

HERE = Path(__file__).resolve().parent
UINT = {'u8': 8, 'u16': 16, 'u32': 32, 'u64': 64, 'usize': 64}
TOKEN = re.compile(r'//[^\n]*|"(?:[^"\\]|\\.)*"|[a-zA-Z_]\w*|0x[\da-fA-F]+|\d+|'
                   r'::|->|=>|\+=|==|!=|<=|>=|&&|\|\||\S')
PREC = {'||': 1, '&&': 2, '==': 3, '!=': 3, '<': 3, '>': 3, '<=': 3, '>=': 3,
        '+': 4, '-': 4, '*': 5, '/': 5, '%': 5, 'as': 6}
OPS = {'+': 'add', '-': 'sub', '*': 'mul', '/': 'quotient', '%': 'remainder'}


class Tokens:
    def __init__(self, tokens):
        self.tokens = list(tokens)[::-1]

    def peek(self):
        return self.tokens[-1] if self.tokens else ''

    def take(self, expected=None):
        token = self.peek()
        require(token and (expected is None or token == expected),
                f'expected {expected or "token"}, got {token or "end of input"}')
        return self.tokens.pop()

    def eat(self, token):
        if self.peek() == token:
            self.take()
            return True
        return False

    def name(self):
        value = self.take()
        require(re.fullmatch('[A-Za-z_][A-Za-z_0-9]*', value), 'expected identifier')
        return value

    def group(self, left, right):
        self.take(left)
        result = []
        depth = 1
        while depth:
            token = self.take()
            depth += (token == left) - (token == right)
            if depth:
                result.append(token)
        return result

    def ty(self):
        if self.eat('['):
            scalar = self.name()
            self.take(';')
            count = int(self.take())
            require(scalar in UINT and 0 < count <= 4096, 'invalid local array')
            self.take(']')
            return ('array', scalar, count)
        if self.eat('&'):
            if self.peek() != '[':
                scalar = self.name()
                require(scalar in UINT, 'invalid scalar reference')
                return ('ref', scalar)
            self.take('[')
            if self.eat('['):
                scalar = self.name()
                self.take(';')
                count = int(self.take())
                require(0 < count <= 2**31-1, 'invalid array length')
                self.take(']')
            else:
                scalar, count = self.name(), 0
                if self.eat(';'):
                    count = int(self.take())
                    require(scalar in UINT and 0 < count <= 2**31-1, 'invalid row')
                    self.take(']')
                    return ('row', scalar, count)
            self.take(']')
            require(scalar in UINT, 'expected unsigned slice element')
            return ('slice', scalar, count)
        if self.eat('Vec'):
            self.take('<')
            scalar = self.name()
            self.take('>')
            require(scalar in UINT, 'unsupported vector element')
            return ('vec', scalar)
        scalar = self.name()
        require(scalar in UINT or scalar == 'bool', f'unsupported type {scalar}')
        return scalar


def cpp(t):
    if isinstance(t, str):
        require(t in UINT or t == 'bool', f'invalid type {t}')
        return t
    if t[0] == 'slice':
        return f'Slice<{t[1]}, {t[2]}>'
    if t[0] == 'array':
        return f'Array<{t[1]}, {t[2]}>'
    if t[0] == 'row':
        return f'Row<{t[1]}, {t[2]}>'
    if t[0] == 'ref':
        return f'const {t[1]}&'
    if t[0] == 'vec':
        return f'Vec<{t[1]}>'
    raise ValueError(f'unsupported ABI type {t}')


@dataclass
class Function:
    public: bool
    signature: list
    body: list
    contract: list

    def types(self):
        s = Tokens(self.signature)
        args = {}
        s.take('(')
        while not s.eat(')'):
            name = s.name()
            require(name not in args, 'duplicate argument')
            s.take(':')
            args[name] = s.ty()
            if not s.eat(','):
                s.take(')')
                break
        s.take('->')
        result = s.ty()
        require(not s.peek(), 'unsupported signature')
        return args, result


def declarations(source, port):
    s = Tokens(t for t in TOKEN.findall(source) if not t.startswith('//'))
    functions = {}
    while s.peek():
        if s.eat('#'):
            inner = s.eat('!')
            attr = s.group('[', ']')
            if inner:
                require(port and attr == ['targets', '(', '"x86_64-linux"', ')'],
                        'foreign crate target requires --port-x86-linux')
            else:
                require(attr in (['total'], ['inline', '(', 'always', ')']), 'unsupported attribute')
            continue
        if s.eat('ghost'):
            s.group('{', '}')
            s.take(';')
            continue
        public = s.eat('pub')
        s.take('fn')
        name = s.name()
        require(name not in functions, 'duplicate function')
        signature = []
        while s.peek() not in ('ensures', '{'):
            signature.append(s.take())
        contract = s.group('{', '}') if s.eat('ensures') else []
        functions[name] = Function(public, signature, s.group('{', '}'), contract)
    return functions


@dataclass
class Value:
    text: str
    ty: object

    def cast_literal(self, expected):
        if self.ty[0] == 'row' and expected == ('slice', self.ty[1], 0):
            return Value(f'{cpp(expected)}{{{self.text}.data, {self.ty[2]}}}', expected)
        if self.ty == 'literal':
            require(expected in UINT and int(self.text, 0) < 1 << UINT[expected],
                    f'invalid literal {self.text} for {expected}')
            return Value(f'{expected}({self.text}ULL)', expected)
        require(self.ty == expected, f'expected {expected}, found {self.ty}')
        return self


class Body(Tokens):
    def __init__(self, fn, functions):
        super().__init__(fn.body)
        self.functions = functions
        self.env, self.result = fn.types()
        self.mutable = set()
        self.deps = set()
        self.serial = 0

    def expr(self, prec=0):
        if self.eat('('):
            v = self.expr()
            self.take(')')
        elif self.eat('*'):
            x = self.expr(7)
            require(x.ty[0] == 'ref', 'expected scalar reference')
            v = Value(x.text, x.ty[1])
        elif self.eat('!'):
            x = self.expr(7).cast_literal('bool')
            v = Value(f'(!{x.text})', 'bool')
        elif self.eat('&'):
            x = self.expr(7)
            if x.ty[0] == 'array':
                v = Value(f'{x.text}.borrow()', ('row', *x.ty[1:]))
            elif x.ty[0] == 'vec':
                v = Value(f'{x.text}.borrow()', ('slice', x.ty[1], 0))
            else:
                require(x.ty in UINT, 'unsupported borrow')
                v = Value(x.text, ('ref', x.ty))
        elif self.peek()[0:1].isdigit():
            v = Value(self.take(), 'literal')
        else:
            name = self.name()
            if name in ('true', 'false'):
                v = Value(name, 'bool')
            elif name in self.env:
                v = Value('v_' + name, self.env[name])
            elif name in self.functions:
                args, result = self.functions[name].types()
                self.deps.add(name)
                self.take('(')
                actual = []
                for t in args.values():
                    if actual:
                        self.take(',')
                    actual.append(self.expr().cast_literal(t).text)
                self.take(')')
                v = Value(f'fn_{name}(' + ', '.join(actual) + ')', result)
            else:
                raise ValueError(f'unknown name {name}')
        while True:
            if self.eat('['):
                index = self.expr().cast_literal('usize')
                self.take(']')
                require(v.ty[0] in ('vec', 'slice', 'row', 'array'), 'not indexable')
                ty = ('row', *v.ty[1:]) if v.ty[0] == 'slice' and v.ty[2] else v.ty[1]
                v = Value(f'{v.text}[{index.text}]', ty)
            elif self.eat('.'):
                method = self.name()
                self.take('(')
                if method == 'len' and v.ty[0] in ('vec', 'row', 'slice', 'array'):
                    v = Value(f'{v.text}.len()', 'usize')
                elif method == 'binary_search' and v.ty[0] == 'slice' and not v.ty[2]:
                    arg = self.expr().cast_literal(('ref', v.ty[1]))
                    v = Value(f'{v.text}.binary_search({arg.text})', 'search')
                elif method in ('sort_unstable', 'push') and v.ty[0] == 'vec':
                    require(v.text in self.mutable, 'mutable vector required')
                    arg = self.expr().cast_literal(v.ty[1]).text if method == 'push' else ''
                    v = Value(f'{v.text}.{method}({arg})', 'void')
                else:
                    raise ValueError(f'unsupported method {method}')
                self.take(')')
            elif PREC.get(self.peek(), -1) >= prec:
                op = self.take()
                if op == 'as':
                    ty = self.ty()
                    require(v.ty in UINT and ty in UINT, 'unsupported cast')
                    v = Value(f'{ty}({v.text})', ty)
                    continue
                rhs = self.expr(PREC[op] + 1)
                ty = rhs.ty if v.ty == 'literal' else v.ty
                require(ty == 'bool' if op in ('&&', '||') else ty in UINT, 'invalid operands')
                a, b = v.cast_literal(ty).text, rhs.cast_literal(ty).text
                if op in OPS:
                    v = Value(f'{OPS[op]}({a}, {b})', ty)
                else:
                    v = Value(f'({a} {op} {b})', 'bool')
            else:
                return v

    def bind(self, name, ty, mutable=False):
        require(name not in self.env, 'shadowing unsupported')
        self.env[name] = ty
        if mutable:
            self.mutable.add('v_' + name)

    def block(self, tail=False, binding=None):
        old = self.env.copy(), self.mutable.copy()
        if binding:
            self.bind(*binding)
        lines = []
        while self.peek() and self.peek() != '}':
            if self.eat('let'):
                mutable = self.eat('mut')
                name = self.name()
                ty = self.ty() if self.eat(':') else None
                self.take('=')
                if self.eat('['):
                    require(ty and ty[0] == 'array', 'array requires an explicit type')
                    values = []
                    while not self.eat(']'):
                        values.append(self.expr().cast_literal(ty[1]).text)
                        if not self.eat(','):
                            self.take(']')
                            break
                    require(len(values) == ty[2], 'array length mismatch')
                    value = cpp(ty) + '{{' + ', '.join(values) + '}}'
                elif self.eat('Vec'):
                    self.take('::')
                    self.take('new')
                    self.take('(')
                    self.take(')')
                    ty = ty or self.result
                    require(ty[0] == 'vec', 'cannot infer vector type')
                    value = cpp(ty) + '{}'
                else:
                    x = self.expr()
                    ty = ty or ('usize' if x.ty == 'literal' else x.ty)
                    require(ty in UINT or ty == 'bool' or ty[0] == 'vec', 'unsupported local')
                    value = x.cast_literal(ty).text
                self.take(';')
                self.bind(name, ty, mutable)
                qualifier = '' if mutable else 'const '
                lines.append(f'{qualifier}auto v_{name} = {value};')
            elif self.peek() in ('if', 'while'):
                op = self.take()
                cond = self.expr().cast_literal('bool')
                self.take('{')
                inner = self.block()
                self.take('}')
                lines.append(f'{op} ({cond.text}) {{\n{inner}\n}}')
            elif self.eat('for'):
                name = self.name()
                self.take('in')
                seq = self.expr()
                require(seq.ty[0] == 'slice', 'expected slice')
                self.serial += 1
                i = f'idx{self.serial}'
                item = ('row', *seq.ty[1:]) if seq.ty[2] else seq.ty[1]
                self.take('{')
                inner = self.block(binding=(name, item))
                self.take('}')
                lines.append(f'for (usize {i}=0; {i}<{seq.text}.len(); ++{i}) {{\n'
                             f'const auto v_{name} = {seq.text}[{i}];\n{inner}\n}}')
            elif self.eat('match'):
                require(tail, 'only tail search matches are supported')
                search = self.expr().cast_literal('search')
                self.take('{')
                self.take('Ok')
                self.take('(')
                at = self.name()
                self.take(')')
                self.take('=>')
                self.bind(at, 'usize')
                yes = self.expr().cast_literal(self.result)
                del self.env[at]
                self.take(',')
                for token in ('Err', '(', '_', ')', '=>'):
                    self.take(token)
                no = self.expr().cast_literal(self.result)
                self.eat(',')
                self.take('}')
                require(not self.peek(), 'expected final match')
                lines.append(f'const auto hit = {search.text};\n'
                             f'if (hit.found) {{ const auto v_{at} = hit.index; return {yes.text}; }}\n'
                             f'return {no.text};')
            elif self.eat('return'):
                x = self.expr().cast_literal(self.result)
                self.take(';')
                lines.append(f'return {x.text};')
            else:
                x = self.expr()
                if self.eat('+='):
                    require(x.text in self.mutable and x.ty in UINT, 'invalid assignment')
                    step = self.expr().cast_literal(x.ty)
                    self.take(';')
                    lines.append(f'{x.text} = add({x.text}, {step.text});')
                elif self.eat('='):
                    base = x.text.split('[', 1)[0]
                    require(base in self.mutable and self.env[base[2:]][0] == 'array'
                            and x.ty in UINT, 'mutable array element required')
                    rhs = self.expr().cast_literal(x.ty)
                    self.take(';')
                    lines.append(f'{x.text} = {rhs.text};')
                elif self.eat(';'):
                    require(x.ty == 'void', 'expected a statement')
                    lines.append(x.text + ';')
                else:
                    require(tail and not self.peek(), 'unexpected trailing tokens')
                    lines.append('return ' + x.cast_literal(self.result).text + ';')
        self.env, self.mutable = old
        return '\n'.join(lines)


def generate(source, entry, port):
    functions = declarations(source, port)
    require(entry in functions and functions[entry].public, 'expected public entry')
    lines = ['#include "slice_core.hpp"', 'namespace rt {']
    contracts = {}
    active = set()

    def visit(name):
        require(name not in active, 'recursive calls unsupported')
        if name in contracts:
            return
        active.add(name)
        fn = functions[name]
        args, result = fn.types()
        require(result in UINT or result == 'bool' or result[0] == 'vec',
                'cannot return borrowed storage')
        body = Body(fn, functions)
        code = body.block(tail=True)
        require(not body.peek(), 'unconsumed body')
        for dep in sorted(body.deps):
            visit(dep)
        active.remove(name)
        contracts[name] = ' '.join(fn.contract)
        params = ', '.join(f'{cpp(t)} v_{k}' for k, t in args.items())
        lines.append(f'static {cpp(result)} fn_{name}({params}) {{\n{code}\n}}')

    visit(entry)
    args, result = functions[entry].types()
    params = list(args.values())
    require(params and params[0][0] == 'slice' and all(t in UINT for t in params[1:])
            and (result in UINT or result == 'bool'), 'expected slice followed by unsigned arguments')
    seq, *rest = params
    width = seq[2] or 1
    suffix = ''.join(f', {cpp(t)} arg{i}' for i,t in enumerate(rest))
    call = ''.join(f', arg{i}' for i in range(len(rest)))
    lines.append(f'''extern "C" __attribute__((visibility("default")))
{cpp(result)} rattle_entry(const {seq[1]}* data, usize count{suffix}) noexcept {{
    // Allow room for a 64-bit key for every scalar in the input.
    if ((!data && count) || count > PTRDIFF_MAX / sizeof(u64) / {width})
        __builtin_trap();
    return fn_{entry}({cpp(seq)}{{data, count}}{call});
}}
}}''')
    return '\n'.join(lines), contracts


def build(path, out, entry, port, level):
    data = path.read_bytes()
    code, contracts = generate(data.decode(), entry, port)
    for suffix in ('', '.cpp', '.ll', '.json'):
        require(Path(str(out)+suffix).resolve() != path.resolve(), 'output conflicts with source')
    with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
        work = Path(tmp)
        snapshot = work/'input.rt'
        snapshot.write_bytes(data)
        subprocess.run([sys.executable, HERE/'parse.py', snapshot], check=True)
        (work/'module.cpp').write_text(code)
        flags = ['clang++', '-arch', 'arm64', '-O'+level]
        subprocess.run([*flags, '-std=c++17', '-I', HERE, '-fvisibility=hidden', '-Werror=return-type',
                        '-S', '-emit-llvm', work/'module.cpp', '-o', work/'module.ll'], check=True)
        subprocess.run([*flags, '-dynamiclib', work/'module.ll', '-o', work/'module.dylib'], check=True)
        sha = lambda data: hashlib.sha256(data).hexdigest()
        report = dict(source_sha256=sha(data), entry=entry, port_x86_linux=port, contracts=contracts,
                      backend='slice library via C++17 and LLVM', optimization=level,
                      binary_sha256=sha((work/'module.dylib').read_bytes()), verified=False)
        (work/'module.json').write_text(json.dumps(report, ensure_ascii=False, indent=2)+'\n')
        for ext in ('.cpp', '.ll', '.json', '.dylib'):
            dest = out if ext == '.dylib' else Path(str(out)+ext)
            (work/('module'+ext)).replace(dest)
    print('ARM64 library:', out, 'entry:', entry, 'functions:', ', '.join(contracts))
