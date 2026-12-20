"""Decoder for binary crates emitted by upstream rattle mir (3237c149)."""
from dataclasses import dataclass
import struct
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
            kind = self.num()
            require(kind < 4, f'unsupported integer tag {kind}')
            return ('u8','u16','u32','u64')[kind]
        if tag == 9:
            return 't'+str(self.index())
        require(tag < 6, f'unsupported type tag {tag}')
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



# Wire format of compiler/encoding/src/checksum.rt (Apache-2.0, Anthropic).
# This detects corruption only. Provenance is recorded separately.
def checksum(data):
    mask = (1 << 64) - 1
    seed = 0x8f3ad52c69e41b7d

    def mix(a, b):
        x = a ^ ((b * 0xd6b14c937e25a8f7) & mask)
        return (((x << 29) | (x >> 35)) * seed) & mask

    lanes = [seed] * 4
    for words in struct.iter_unpack('<4Q', data + bytes(32 - len(data) % 32)):
        lanes = [mix(a, b) for a, b in zip(lanes, words)]
    result = len(data)
    for lane in lanes:
        result = mix(result, lane)
    return result.to_bytes(8, 'little')


VERSION = b'rattle 178810e5606b0129 '


class Module:
    """Index the packed records, then decode only reachable bodies."""
    def __init__(self, data):
        r = Reader(data)
        header = VERSION + b'mir\n'
        require(r.read(len(header)) == header, 'unsupported MIR version')
        versions = r.read(18)
        require(versions[:10] == bytes([10])+bytes(9) and
                checksum(versions[8:10]) == versions[10:], 'unsupported MIR versions')
        require(checksum(r.read(4)) == r.read(8), 'invalid compilation limits')
        start = r.pos
        require(checksum(data[start:-8]) == data[-8:], 'MIR checksum mismatch')
        self.names, self.records, self.functions = {}, {}, {}
        for _ in range(r.index()):
            key = r.item()
            name = r.read(r.index()).decode()
            require(key not in self.records and name, 'duplicate ID or empty name')
            self.names[key] = name
            offset = r.pos
            r.read(r.num(4))
            self.records[key] = data[offset:r.pos]
        self.table = data[start:r.pos]
        require(self.names, 'no functions in MIR')
        for _ in range(r.index()):
            r.item()
            r.read(r.index())
            r.read(r.num(4))
        require(r.index() == 0 and r.pos+8 == len(data), 'foreign declarations or trailing bytes')

    def select(self, entry):
        if entry is None and len(self.names) == 1:
            return next(iter(self.names))
        entry = entry or 'main'
        matches = [key for key, name in self.names.items()
                   if name == entry or name.rsplit('::', 1)[-1] == entry]
        require(len(matches) == 1, f'unknown or ambiguous entry {entry}; choose --entry from '
                + ', '.join(self.names.values())[:500])
        return matches[0]

    def __contains__(self, key):
        return key in self.records

    def __getitem__(self, key):
        if key not in self.functions:
            self.functions[key] = Reader(self.records[key]).function(self.names[key])
        return self.functions[key]
