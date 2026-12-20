"""Decoder for the checked Bob kernel emitted by upstream rattle mir (3237c149)."""
from dataclasses import dataclass
from backend import require


@dataclass
class Function:
    name: str
    terms: list
    params: list
    result: str
    variables: list
    body: list


class Reader:
    def __init__(self, data):
        self.data = data
        self.pos = 0

    def read(self, size):
        start = self.pos
        self.pos += size
        require(self.pos <= len(self.data), 'truncated MIR')
        return self.data[start:self.pos]

    def num(self, n=1):
        return int.from_bytes(self.read(n), 'little')

    def index(self):
        first = self.num()
        return self.num(4) if first == 255 else first

    def items(self, fn):
        count = self.index()
        if not count:
            return []
        size = self.num(4)
        end = self.pos + size
        require(count-1 <= size and end <= len(self.data), 'invalid MIR list length')
        values = [fn() for _ in range(count-1)]
        require(self.pos == end, f'list ends at {end}, read {self.pos}')
        return values

    def item(self):
        return self.read(8).hex()

    def ty(self):
        tag = self.num()
        if tag == 6:
            return ('u8','u16','u32','u64')[self.num()]
        if tag == 9:
            return 't'+str(self.index())
        return ('unit','bool','usize','isize','raw','ptr')[tag]

    def term(self):
        tag = self.num()
        if tag == 0:
            return self.ty()
        if tag in (4, 8):
            return ('named' if tag == 4 else 'impl', self.item(), self.items(self.index))
        if tag == 5:
            return ('const', self.num(8))
        if tag in (6, 9):
            return ('array' if tag == 6 else 'part', self.index(), self.index())
        if tag == 1:
            return ('fixed', self.ty(), self.num(8))
        raise ValueError(f'unknown term {tag} at {self.pos}')

    def operand(self):
        tag = self.num()
        if tag == 0:
            return self.index()
        require(tag == 1, 'unsupported operand')
        return (self.ty(), self.num(8))

    def arg(self):
        require(self.num() == 0, 'unknown generic argument')
        return self.index()

    def projection(self):
        tag = self.num()
        if tag == 0:
            return ('field', self.index(), self.index())
        require(tag in (1,2), 'unsupported projection')
        return ('element' if tag == 1 else 'further', self.operand())

    def place(self):
        return self.operand(), self.ty(), self.items(self.projection)

    def value(self):
        tag = self.num()
        if tag == 0:
            return ('copy', self.operand())
        if tag == 1:
            return ('unary', self.num(), self.ty(), self.operand())
        if tag == 2:
            op = self.num()
            mode = self.num() if op < 9 or op in (14, 15) else None
            return ('binary', op, mode, self.ty(), self.operand(), self.operand())
        if tag in (4, 5, 7):
            return ('cast', tag, self.ty(), self.ty(), self.operand())
        if tag == 10:
            return ('construct', self.ty(), self.index(), self.items(self.operand))
        if tag == 11:
            return ('extract', self.operand(), self.index(), self.index())
        if tag == 12:
            return ('variant', self.operand())
        if tag in (13,14,15):
            return (('load','addr','tag')[tag-13], self.place())
        raise ValueError(f'unsupported value {tag} at {self.pos}')

    def wide(self):
        tag = self.num()
        require(tag in (0, 1, 2), 'invalid wide constant')
        return self.index() if tag == 0 else self.num(8*tag)

    def stmt(self):
        tag = self.num()
        if tag == 0:
            return ('set', self.index(), self.value())
        if tag == 1:
            return ('store', self.place(), self.operand())
        if tag == 4:
            dest, kind = self.index(), self.num()
            require(kind in (0,1), 'indirect call')
            fn = self.item() if not kind else (self.arg(), self.item(), self.index())
            return ('call', dest, fn, self.items(self.arg), self.items(self.operand))
        if tag == 6:
            return ('storage', self.index(), self.ty(), self.items(self.stmt))
        if tag == 8:
            return ('if', self.operand(), self.items(self.stmt), self.items(self.stmt))
        if tag == 9:
            return ('switch', self.operand(), self.items(lambda: (self.items(self.wide), self.items(self.stmt))), self.items(self.stmt))
        if tag in (10,11):
            return ('block' if tag == 10 else 'loop', self.items(self.stmt))
        if tag == 12:
            return ('exit', self.index())
        if tag == 13:
            return ('return', self.operand())
        if tag == 16:
            return ('unreachable',)
        raise ValueError(f'unsupported statement {tag} at {self.pos}')

    def function(self, name):
        end = self.num(4) + self.pos
        require(self.index() == 0, 'generic entry')
        terms, params, result = self.items(self.term), self.items(self.ty), self.ty()
        variables = self.items(self.ty)
        require(self.num() == 0, 'coroutine')
        body = self.items(self.stmt)
        require(end == self.pos, f'bad function end {end}, read {self.pos}')
        return Function(name, terms, params, result, variables, body)


def decode(data):
    r = Reader(data)
    require(r.read(28) == b'rattle 178810e5606b0129 mir\n', 'wrong MIR revision')
    r.read(30)
    require(r.num() == 9, 'unexpected function count')
    result = {}
    for _ in range(9):
        key = r.item()
        name = r.read(r.num()).decode()
        result[key] = r.function(name)
    require(r.read(2) == b'\0\0' and r.pos+8 == len(data), 'unexpected kernel footer')
    return result
