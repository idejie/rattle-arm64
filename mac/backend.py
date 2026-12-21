"""Small unverified backend for AnTT's normalized Rattle MIR, pinned to 3237c149."""
import re
from dataclasses import dataclass

U8 = ('int', 'u8')
UNSIGNED = {('int', f'u{n}'): n for n in (8, 16, 32, 64)}
UNSIGNED['usize'] = 64
WIDTH = {**UNSIGNED, 'unit': 8, 'bool': 8}


@dataclass(frozen=True)
class Aggregate:
    name: str
    fields: tuple


def ir_type(ty):
    if ty == 'non_null':
        return 'ptr'
    if isinstance(ty, Aggregate):
        return '{ ' + ', '.join(map(ir_type, ty.fields)) + ' }'
    return f'i{width(ty)}'


def width(ty):
    require(ty in WIDTH, f'unsupported scalar type {ty}')
    return WIDTH[ty]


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


def items(tokens):
    """Split a MIR cons list without splitting its nested lists."""
    if tokens == '[]':
        return []
    require(tokens and tokens[-1] == '[]', 'missing list terminator')
    result, part = [], []
    for token in tokens[:-1]:
        if token == '∷':
            require(part, 'empty list item')
            result.append(tuple(part))
            part = []
        else:
            part.append(token)
    require(not part, 'missing list separator')
    return result


def resolve(node, terms):
    if isinstance(node, tuple):
        if len(node) == 2 and node[0] == 'generic':
            require(node[1] in terms, f'unsupported MIR type {node}')
            return terms[node[1]]
        return tuple(resolve(x, terms) for x in node)
    return node


def type_list(text, terms):
    return tuple(resolve(t[0] if len(t) == 1 else t, terms)
                 for t in items(body_tree(text)))


def type_table(text, structs):
    types = {}
    for i, term in enumerate(items(body_tree(text))):
        match term:
            case ('type_term', ty) if ty in WIDTH or ty == 'non_null':
                types[str(i)] = ty
            case ('named_term', '4294967296', '[]'):
                # Never has no inhabitants. Early returns leave dead stores of this type.
                types[str(i)] = Aggregate('never', ())
            case ('named_term', name, '[]') if name in structs:
                types[str(i)] = structs[name]
            case ('named_term', name, args) if name.isdigit() and isinstance(args, tuple):
                ids = items(args)
                # The pinned frontend numbers built-in tuple types by arity.
                if int(name) == 18446744090889420800 + len(ids):
                    require(all(len(k) == 1 and k[0] in types for k in ids), 'bad tuple fields')
                    types[str(i)] = Aggregate(name, tuple(types[k[0]] for k in ids))
    return types


@dataclass
class Function:
    params: tuple
    result: object
    variables: tuple
    body: tuple


def parse_mir(raw):
    text = ' '.join(raw.replace('RattleLanguage.Syntax.', '').split())
    match = re.fullmatch(r'success (\d+) \((.*)\[\]\)', text)
    require(match, 'reference frontend refused or unexpected MIR: ' + text[:220])
    entry, definitions = match.groups()
    functions, structs = {}, {}
    prefix = (r'RattleReference\.Encoding\.BuiltIn\.of_(code|type) (\d+) record '
              r'\{generics = record \{parameter_count = 0; terms = ([^{}]*)\}; ')
    header = re.compile(prefix + (
        r'(?:parameters = ([^;]+); result = ([^;]+); variables = ([^;]+); body = ([^{}]+)'
        r'|variants = \(([^()]+)\) ∷ \[\]; repr = record \{orders = \[\]; discriminants = \[\]; '
        r'tag = std\.Option\.none; align = 1; valid = std\.Option\.none\}; hides_niche = std\.Bool\.false)'
        r'\} ∷ '))
    records = []
    offset = 0
    while offset < len(definitions):
        m = header.match(definitions, offset)
        require(m, 'unsupported MIR definition: ' + definitions[offset:offset+180])
        kind, name, table, params, result, variables, body, fields = m.groups()
        offset = m.end()
        if kind == 'type':
            require(fields and name not in structs, 'invalid struct')
            members = type_list(fields, type_table(table, structs))
            for member in members:
                ir_type(member)
            structs[name] = Aggregate(name, members)
        else:
            require(body, 'invalid function')
            records.append((name, table, params, result, variables, body))
    for name, table, params, result, variables, body in records:
        require(name not in functions, 'duplicate function')
        terms = type_table(table, structs)
        inputs = type_list(params, terms)
        locals_ = type_list(variables, terms)
        ret, = type_list(result + ' ∷ []', terms)
        functions[name] = Function(inputs, ret, inputs + locals_, resolve(body_tree(body), terms))
    require(entry in functions and not functions[entry].params and functions[entry].result == U8,
            'expected main() -> u8')
    return entry, functions


class Emitter:
    """Typed locals and scoped stack slots. Branch depths count only blocks and loops."""
    def __init__(self, functions):
        self.functions = functions
        self.lines = []
        self.slots = {}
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

    def local(self, n):
        require(isinstance(n, str) and n.isdigit() and int(n) < len(self.fn.variables),
                f'invalid local {n}')
        return self.fn.variables[int(n)]

    def slot(self, n):
        ty = self.storage.get(n, self.local(n))
        bits = ir_type(ty)
        require(self.slots.setdefault(n, bits) == bits, 'inconsistent slot width')
        return ty, '%s' + n

    def place(self, node):
        match node:
            case ('deref', ('copy', n), ty) if n in self.storage and self.storage[n] == ty:
                return self.slot(n)
            case ('field_of', parent, '0', index) if index.isdigit():
                record, ptr = self.place(parent)
                require(isinstance(record, Aggregate) and int(index) < len(record.fields),
                        'invalid field')
                field = self.instr(f'getelementptr {ir_type(record)}, ptr {ptr}, i32 0, i32 {index}')
                return record.fields[int(index)], field
        raise ValueError(f'unsupported place {node}')

    def read(self, location):
        ty, ptr = location
        return ty, self.instr(f'load {ir_type(ty)}, ptr {ptr}')

    def write(self, location, value):
        ty, ptr = location
        actual, arg = value
        require(actual == ty, f'cannot store {actual} in {ty}')
        self.emit(f'store {ir_type(ty)} {arg}, ptr {ptr}')

    def checked(self, node, expected):
        ty, value = self.value(node)
        require(ty == expected, f'expected {expected}, got {ty}')
        return value

    def guard(self, test):
        ok = self.fresh()
        self.emit(f'br i1 {test}, label %{ok}, label %fault')
        self.label(ok)

    def value(self, node):
        match node:
            case ('function_pointer', ('function', target, '[]')) if target in self.functions:
                return 'non_null', '@rt' + target
            case ('unary', 'not', 'bool', arg):
                x = self.checked(arg, 'bool')
                return 'bool', self.instr(f'xor i8 {x}, 1')
            case ('construct', Aggregate() as ty, '0', args):
                values = items(args)
                require(len(values) == len(ty.fields), 'invalid field count')
                result = 'poison'
                for i, (field, value) in enumerate(zip(ty.fields, values)):
                    x = self.checked(value, field)
                    result = self.instr(f'insertvalue {ir_type(ty)} {result}, {ir_type(field)} {x}, {i}')
                return ty, result
            case ('constant', ty, n) if ty in WIDTH and n.isdigit():
                limit = 1 if ty == 'unit' else 2 if ty == 'bool' else 1 << width(ty)
                require(int(n) < limit, f'constant out of range for {ty}')
                return ty, n
            case ('copy', n) if n not in self.storage:
                return self.read(self.slot(n))
            case ('load', place):
                return self.read(self.place(place))
            case ('operand', arg):
                return self.value(arg)
            case ('cast', src, dst, arg) if src in UNSIGNED and dst in UNSIGNED:
                value = self.checked(arg, src)
                a, b = width(src), width(dst)
                if a == b:
                    return dst, value
                op = 'zext' if a < b else 'trunc'
                return dst, self.instr(f'{op} i{a} {value} to i{b}')
            case ('binary', op, ty, left, right) if ty in UNSIGNED:
                a, b = self.checked(left, ty), self.checked(right, ty)
                bits = width(ty)
                if op in ('eq', 'ne', 'lt', 'le', 'gt', 'ge'):
                    pred = op if op in ('eq', 'ne') else 'u' + op
                    test = self.instr(f'icmp {pred} i{bits} {a}, {b}')
                    return 'bool', self.instr(f'zext i1 {test} to i8')
                if op in (('div', 'strict'), ('rem', 'strict')):
                    self.guard(self.instr(f'icmp ne i{bits} {b}, 0'))
                    return ty, self.instr(f'u{op[0]} i{bits} {a}, {b}')
                if op in (('mul', 'strict'), ('add', 'strict'), ('sub', 'strict')):
                    # The full product fits at double width. Unsigned underflow
                    # wraps at that width and also exceeds the narrow maximum.
                    wide = 2 * bits
                    x = self.instr(f'zext i{bits} {a} to i{wide}')
                    y = self.instr(f'zext i{bits} {b} to i{wide}')
                    z = self.instr(f'{op[0]} i{wide} {x}, {y}')
                    self.guard(self.instr(f'icmp ule i{wide} {z}, {(1 << bits)-1}'))
                    return ty, self.instr(f'trunc i{wide} {z} to i{bits}')
        raise ValueError(f'unsupported MIR value {node}')

    def statement(self, node):
        match node:
            case 'skip':
                return
            case ('seq', first, rest):
                self.statement(first)
                self.statement(rest)
            case ('with_storage', n, ty, inner) if n not in self.storage and (
                    ty in WIDTH or ty == 'non_null' or isinstance(ty, Aggregate)):
                require(self.local(n) == 'non_null', 'expected storage pointer')
                self.storage[n] = ty
                self.statement(inner)
                del self.storage[n]
            case ('store', place, arg):
                self.write(self.place(place), self.value(arg))
            case ('assign', n, arg):
                require(n not in self.storage, 'cannot assign storage pointer')
                self.write(self.slot(n), self.value(arg))
            case ('call', n, ('function', target, '[]'), args) if target in self.functions:
                parts = items(args)
                fn = self.functions[target]
                require(len(parts) == len(fn.params), 'bad call')
                params = ', '.join(f'{ir_type(t)} {self.checked(x, t)}' for x, t in zip(parts, fn.params))
                result = self.instr(f'call {ir_type(fn.result)} @rt{target}({params})')
                require(n not in self.storage, 'cannot assign storage pointer')
                self.write(self.slot(n), (fn.result, result))
            case ('call', n, ('indirect', pointer), args) if n not in self.storage:
                # Text MIR erases callback signatures. Accept scalar calls from
                # trusted, type-checked input only, with no aggregate ABI assumptions.
                target = self.checked(pointer, 'non_null')
                values = [self.value(arg) for arg in items(args)]
                ret = self.local(n)
                require(ret in UNSIGNED and all(t in UNSIGNED for t, _ in values),
                        'unsupported callback signature')
                params = ', '.join(f'{ir_type(t)} {x}' for t, x in values)
                result = self.instr(f'call {ir_type(ret)} {target}({params})')
                self.write(self.slot(n), (ret, result))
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
                flag = self.instr(f"icmp ne i8 {self.checked(test, 'bool')}, 0")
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
                self.emit(f'ret {ir_type(self.fn.result)} {self.checked(arg, self.fn.result)}')
                self.label(self.fresh())
            case 'unreachable':
                self.emit('br label %fault')
                self.label(self.fresh())
            case _:
                raise ValueError(f'unsupported MIR statement {str(node)[:150]}')

    def function(self, name):
        self.fn = fn = self.functions[name]
        args = ', '.join(f'{ir_type(t)} %a{i}' for i, t in enumerate(fn.params))
        for i, t in enumerate(fn.params):
            self.write(self.slot(str(i)), (t, f'%a{i}'))
        self.statement(fn.body)
        self.emit('br label %fault')
        self.label('fault')
        self.emit('call void @llvm.trap()')
        self.emit('unreachable')
        slots = [f'  %s{i} = alloca {self.slots[i]}' for i in sorted(self.slots, key=int)]
        return '\n'.join([f'define internal {ir_type(fn.result)} @rt{name}({args}) {{', 'entry:', *slots, *self.lines, '}'])


def llvm(raw):
    entry, functions = parse_mir(raw)
    code = [Emitter(functions).function(name) for name in functions]
    return '\n\n'.join(['declare void @llvm.trap()', *code, f'''define i32 @main() {{
  %byte = call i8 @rt{entry}()
  %status = zext i8 %byte to i32
  ret i32 %status
}}
'''])
