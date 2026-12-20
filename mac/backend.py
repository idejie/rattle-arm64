"""Small unverified backend for AnTT's normalized Rattle MIR, pinned to 3237c149."""
import re
from dataclasses import dataclass

U8 = ('int', 'u8')
SCALAR = (U8, 'unit', 'bool')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def body_tree(text):
    # AnTT prints applications with parentheses around non-atomic arguments.
    stack = [[]]
    for tok in re.findall(r'\(|\)|[^()\s]+', text):
        if tok == '(':
            stack.append([])
        elif tok == ')':
            require(len(stack) > 1, 'unmatched MIR parenthesis')
            args = tuple(stack.pop())
            stack[-1].append(args)
        else:
            stack[-1].append(tok)
    require(len(stack) == 1, 'incomplete MIR')
    return tuple(stack[0])


@dataclass
class Function:
    argc: int
    body: tuple


def parse_mir(raw):
    text = ' '.join(raw.replace('RattleLanguage.Syntax.', '').split())
    match = re.fullmatch(r'success (\d+) \((.*)\[\]\)', text)
    require(match, 'reference frontend refused or unexpected MIR: ' + text[:220])
    entry, definitions = match.groups()
    functions = {}
    header = re.compile(
        r'RattleReference\.Encoding\.BuiltIn\.of_code (\d+) record \{generics = record '
        r'\{parameter_count = 0; terms = [^{}]*\}; parameters = ((?:int u8 ∷ )*)\[\]; '
        r'result = int u8; variables = [^{};]*; body = ([^{}]+)\} ∷ ')
    while definitions:
        m = header.match(definitions)
        require(m, 'only non-generic u8 functions are supported: ' + definitions[:240])
        name, params, body = m.groups()
        require(name not in functions, 'duplicate function')
        functions[name] = Function(params.count('∷'), body_tree(body))
        definitions = definitions[m.end():]
    require(entry in functions and not functions[entry].argc, 'invalid main')
    return entry, functions


class Emitter:
    """Byte locals and scoped stack slots. Branch depths count only blocks and loops."""
    def __init__(self, functions):
        self.functions = functions
        self.lines = []
        self.slots = set()
        self.storage = {}
        self.labels = []
        self.serial = 0

    def fresh(self):
        self.serial += 1
        return f't{self.serial}'

    def emit(self, line):
        self.lines.append('  ' + line)

    def instr(self, expr):
        name = '%' + self.fresh()
        self.emit(f'{name} = {expr}')
        return name

    def label(self, name):
        self.lines.append(name + ':')

    def slot(self, n):
        require(isinstance(n, str) and n.isdigit(), 'invalid local')
        self.slots.add(n)
        return '%s' + n

    def place(self, node):
        match node:
            case ('deref', ('copy', n), ty) if n in self.storage and self.storage[n] == ty:
                return self.slot(n)
        raise ValueError(f'unsupported place {node}')

    def value(self, node):
        match node:
            case ('constant', ty, n) if ty in SCALAR and n.isdigit() and int(n) <= 255:
                return n
            case ('copy', n) if n not in self.storage:
                return self.instr(f'load i8, ptr {self.slot(n)}')
            case ('load', place):
                return self.instr(f'load i8, ptr {self.place(place)}')
            case ('operand', arg):
                return self.value(arg)
            case ('binary', op, ty, left, right) if ty == U8:
                a, b = self.value(left), self.value(right)
                if op in ('eq', 'ne', 'lt', 'le', 'gt', 'ge'):
                    pred = op if op in ('eq', 'ne') else 'u' + op
                    test = self.instr(f'icmp {pred} i8 {a}, {b}')
                    return self.instr(f'zext i1 {test} to i8')
                if op in (('mul','strict'), ('add','strict'), ('sub','strict')):
                    # A u8 product fits in i16. Underflow also fails the unsigned range test.
                    x = self.instr(f'zext i8 {a} to i16')
                    y = self.instr(f'zext i8 {b} to i16')
                    z = self.instr(f'{op[0]} i16 {x}, {y}')
                    safe = self.instr(f'icmp ule i16 {z}, 255')
                    ok = self.fresh()
                    self.emit(f'br i1 {safe}, label %{ok}, label %fault')
                    self.label(ok)
                    return self.instr(f'trunc i16 {z} to i8')
        raise ValueError(f'unsupported MIR value {node}')

    def statement(self, node):
        match node:
            case 'skip':
                return
            case ('seq', first, rest):
                self.statement(first)
                self.statement(rest)
            case ('with_storage', n, ty, inner) if ty in SCALAR and n not in self.storage:
                self.storage[n] = ty
                self.statement(inner)
                del self.storage[n]
            case ('store', place, arg):
                self.emit(f'store i8 {self.value(arg)}, ptr {self.place(place)}')
            case ('assign', n, arg):
                self.emit(f'store i8 {self.value(arg)}, ptr {self.slot(n)}')
            case ('call', n, ('function', target, '[]'), args) if target in self.functions:
                parts, arg = [], []
                for token in (() if args == '[]' else args):
                    if token == '∷':
                        parts.append(tuple(arg))
                        arg = []
                    else:
                        arg.append(token)
                require((args == '[]' or arg == ['[]']) and
                        len(parts) == self.functions[target].argc, 'bad call')
                params = ', '.join('i8 ' + self.value(x) for x in parts)
                result = self.instr(f'call i8 @rt{target}({params})')
                self.emit(f'store i8 {result}, ptr {self.slot(n)}')
            case ('block' | 'loop' as kind, body):
                dest = self.fresh()
                if kind == 'loop':
                    self.emit(f'br label %{dest}')
                    self.label(dest)
                self.labels.append(dest)
                self.statement(body)
                self.labels.pop()
                self.emit(f'br label %{dest}')
                self.label(dest if kind == 'block' else self.fresh())
            case ('cond', test, yes, no):
                a, b, join = self.fresh(), self.fresh(), self.fresh()
                flag = self.instr(f'icmp ne i8 {self.value(test)}, 0')
                self.emit(f'br i1 {flag}, label %{a}, label %{b}')
                for label, branch in ((a, yes), (b, no)):
                    self.label(label)
                    self.statement(branch)
                    self.emit(f'br label %{join}')
                self.label(join)
            case ('exit', depth) if depth.isdigit() and int(depth) < len(self.labels):
                self.emit('br label %' + self.labels[-1-int(depth)])
                self.label(self.fresh())  # dead continuation until the next enclosing join
            case ('return', arg):
                self.emit(f'ret i8 {self.value(arg)}')
                self.label(self.fresh())
            case 'unreachable':
                self.emit('br label %fault')
                self.label(self.fresh())
            case _:
                raise ValueError(f'unsupported MIR statement {str(node)[:150]}')

    def function(self, name):
        fn = self.functions[name]
        args = ', '.join(f'i8 %a{i}' for i in range(fn.argc))
        for i in range(fn.argc):
            self.emit(f'store i8 %a{i}, ptr {self.slot(str(i))}')
        self.statement(fn.body)
        self.emit('br label %fault')
        self.label('fault')
        self.emit('call void @llvm.trap()')
        self.emit('unreachable')
        slots = [f'  %s{i} = alloca i8' for i in sorted(self.slots, key=int)]
        return '\n'.join([f'define internal i8 @rt{name}({args}) {{', 'entry:', *slots, *self.lines, '}'])


def llvm(raw):
    entry, functions = parse_mir(raw)
    code = [Emitter(functions).function(name) for name in functions]
    return '\n\n'.join(['declare void @llvm.trap()', *code, f'''define i32 @main() {{
  %byte = call i8 @rt{entry}()
  %status = zext i8 %byte to i32
  ret i32 %status
}}
'''])
