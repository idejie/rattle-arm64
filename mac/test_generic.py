"""Exercise independent upstream crates with and without the optional Z3 checker."""
import ctypes as c
from pathlib import Path
import random
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
fixtures = here/'fixtures/generic'
u8, u16, u32, u64 = c.c_uint8, c.c_uint16, c.c_uint32, c.c_uint64


def test(work, opt, prove):
    def compile_fn(crate, name, result, *params):
        mir = fixtures/(crate+'.rtm')
        out = work/((name or crate)+'.dylib')
        verify_entry = prove and opt == '-O3' and (crate == 'quantities' or name in ('choose', 'constant'))
        subprocess.run([sys.executable, here/'rattle', 'library', mir.with_suffix('.rt'), '--official-mir', mir,
                        *(['--entry', name] if name else []), *(['--prove-scalar'] if verify_entry else []), opt, '-o', out], check=True)
        fn = c.CDLL(str(out)).rattle_entry
        fn.argtypes, fn.restype = params, result
        if verify_entry:
            from verify_scalar import verify, check
            body, code = verify(mir, out)
            if crate == 'quantities':
                source = mir.with_suffix('.rt').read_text()
                check(body, code, source)
                for wrong in ('65535', '4295032832'):
                    try:
                        check(body, code, source.replace('65536 + b', wrong+' + b'))
                    except ValueError as error:
                        assert 'counterexample' in str(error)
                    else:
                        raise AssertionError('wrong postcondition accepted')
                # Change the LSL amount in the actual ORR instruction.
                assert code[0] & 0xffe00000 == 0x2a000000
                try:
                    check(body, [code[0] ^ (1 << 10), *code[1:]])
                except ValueError as error:
                    assert 'counterexample' in str(error)
                else:
                    raise AssertionError('wrong shift accepted')
        return fn

    tally = compile_fn('metrics', 'metrics::tally', u64, c.POINTER(u16), c.c_size_t)
    read = compile_fn('metrics', 'read_at', u32, c.POINTER(u32), c.c_size_t, c.c_size_t)
    choose = compile_fn('metrics', 'choose', u32, u32, u32)
    bits = compile_fn('metrics', 'rotate_sum', u32, u32, u32)
    constant = compile_fn('metrics', 'constant', u8)
    combine = compile_fn('quantities', None, u32, u16, u16)
    score = compile_fn('score', None, u64, u64, u64)
    last = compile_fn('growth', 'last', u64, c.POINTER(u64), c.c_size_t)
    count = compile_fn('growth', 'count', c.c_size_t, c.POINTER(u64), c.c_size_t)
    assert constant() == 19
    assert 'call i8 @push_reserved(' in (work/'last.dylib.ll').read_text()
    assert 'call i8 @push(' in (work/'count.dylib.ll').read_text()
    rng = random.Random(783)
    for size in (0, 1, 4, 5, 17, 1025):
        values = [rng.getrandbits(16) for _ in range(4*size)]
        assert tally((u16*len(values))(*values), size) == sum(values[1::2])
        data = (u64*size)(*values[:size])
        assert count(data, size) == 2*size + 1
        assert last(data, size) == (values[size-1] if size else 0)
        xs = (u32*size)(*values[:size])
        for i in range(size):
            assert read(xs, size, i) == values[i]
    for x, y in [(0, 0), (2**64-1, 2**64-1), (0, 2**32-1)] + [
            (rng.getrandbits(64), rng.getrandbits(64)) for _ in range(1000)]:
        assert score(x, y) == x % 257 + y // 5
        a, b = x & 0xffffffff, y & 0xffffffff
        assert choose(a, b) == abs(a-b)
        assert bits(a, b) == (a ^ b) & 255
        assert combine(a & 65535, b & 65535) == (a & 65535)*65536 + (b & 65535)

    changed = work/'changed.rt'
    changed.write_bytes((fixtures/'score.rt').read_bytes()+b'\n')
    for args in (['library', changed, '--official-mir', fixtures/'score.rtm'],
                 ['link', fixtures/'metrics.rtm'],
                 ['link', fixtures/'metrics.rtm', '--entry', 'absent']):
        proc = subprocess.run([sys.executable, here/'rattle', *args, '-o', work/'bad'], capture_output=True)
        assert proc.returncode and not (work/'bad').exists()
    if prove:
        proc = subprocess.run([sys.executable, here/'rattle', 'link', fixtures/'metrics.rtm', '--entry', 'tally',
                               opt, '--prove-scalar', '-o', work/'bad'], capture_output=True)
        assert proc.returncode and not (work/'bad').exists()
    print(opt, 'four crates, nine entry points and negative checks passed')


if __name__ == '__main__':
    for level in ('-O0', '-O3'):
        with tempfile.TemporaryDirectory() as tmp:
            test(Path(tmp), level, '--prove' in sys.argv)
