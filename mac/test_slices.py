"""Check native slice code generation, boundary traps and source sensitivity."""
import ctypes as ct
from pathlib import Path
import signal
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent


def pick(path, count, row, index):
    fn = ct.CDLL(str(path)).rattle_entry
    fn.argtypes = [ct.POINTER(ct.c_uint32)] + [ct.c_size_t]*3
    fn.restype = ct.c_uint32
    return fn((ct.c_uint32*6)(0, 1, 2, 3, 42, 4294967295), count, row, index)


def test(work):
    source = here/'examples/slices.rt'
    for opt in ('-O0', '-O3'):
        path = work/('pick'+opt+'.dylib')
        subprocess.run([here/'rattle', 'slice-library', source, '--entry', 'pick', opt, '-o', path], check=True)
        assert pick(path, 2, 1, 1) == 42
        assert pick(path, 2, 1, 2) == 4294967295
        for count, row, index in [(0, 0, 0), (2, 2, 0), (2, 0, 3), (2**63//24+1, 0, 0), (2**64-1, 0, 0)]:
            result = subprocess.run([sys.executable, __file__, path, str(count), str(row), str(index)])
            assert result.returncode == -signal.SIGTRAP, result
    changed = work/'changed.rt'
    changed.write_text(source.read_text().replace('read(rows[i], j)', 'read(rows[i], 0)'))
    subprocess.run([here/'rattle', 'slice-library', changed, '--entry', 'pick', '-O3', '-o', work/'changed'], check=True)
    assert pick(work/'changed', 2, 1, 1) == 3
    for old, new, message in [('let mut copy', 'let copy', 'mutable array'),
                              ('[0, 1, 2]', '[0, 1]', 'length mismatch'),
                              ('i: usize', 'i: u8', 'expected usize')]:
        changed.write_text(source.read_text().replace(old, new))
        result = subprocess.run([here/'rattle', 'slice-library', changed, '--entry', 'pick', '-o', work/'bad'],
                                capture_output=True, text=True)
        assert result.returncode and message in result.stderr and not (work/'bad').exists(), result
    print('Slice profile tests passed')


if __name__ == '__main__':
    if len(sys.argv) == 5:
        pick(sys.argv[1], *map(int, sys.argv[2:]))
    else:
        with tempfile.TemporaryDirectory() as tmp:
            test(Path(tmp))
