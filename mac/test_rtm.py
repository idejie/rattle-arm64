"""Test official MIR replay without compiling any C++, Rust or Rattle source."""
import ctypes as ct
import json
from pathlib import Path
import random
import signal
import subprocess
import sys
import tempfile

from rtm import Module

here = Path(__file__).resolve().parent
fixture = here/'fixtures/bob/kernel.rtm'
u32 = ct.c_uint32
u64 = ct.c_uint64


def entry(path):
    fn = ct.CDLL(str(path)).rattle_entry
    fn.argtypes = [ct.POINTER(u32), ct.c_size_t, u32]
    fn.restype = ct.c_bool
    return fn


def model(faces, n):
    # Direct reading of InRange, Nodup, and reverse membership in Bob's spec.
    keys = [(a,b) for t in faces for a,b in zip(t, t[1:]+t[:1])]
    directed = set(keys)
    return len(keys) == len(directed) and all(
        a < n and b < n and a != b and (b,a) in directed for a,b in directed)


def test(work):
    data = fixture.read_bytes()
    assert len(Module(data).names) == 9
    for opt in ['-O0','-O3']:
        dylib = work/f'kernel{opt}.dylib'
        subprocess.run([here/'rattle','link',fixture,'--entry','is_closed',opt,'-o',dylib], check=True)
        assert 'libc++' not in subprocess.check_output(['otool','-L',dylib],text=True)
        assert not json.loads(Path(str(dylib)+'.json').read_text())['verified']
        fn = entry(dylib)
        assert fn(None,0,0)
        for n in [1, (2**63-1)//24+1]:
            proc = subprocess.run([sys.executable, __file__, dylib, str(n)])
            assert proc.returncode == -signal.SIGTRAP, proc
        rng = random.Random(73)
        for i in range(1500):
            n = rng.choice([3, 7, 31, 65535, 2**32-1])
            faces = [tuple(rng.randrange(n) for _ in range(3)) for _ in range(rng.randrange(1,10))]
            if i % 2:
                faces += [t[::-1] for t in faces]
            buf = (u32*(3*len(faces)))(*(v for t in faces for v in t))
            assert fn(buf,len(faces),n) == model(faces,n)
        print(opt, '1500 spec comparisons passed')

    # Test the exact LLVM sort helper with arbitrary keys, including duplicates.
    wrapper = '''
define void @inspect_sort(ptr %p, i64 %n) {
  %a = insertvalue %slice poison, ptr %p, 0
  %s = insertvalue %slice %a, i64 %n, 1
  %unused = call i8 @sort(%slice %s)
  ret void
}
'''
    ll = work/'sort.ll'
    ll.write_text(Path(str(dylib)+'.ll').read_text()+wrapper)
    subprocess.run(['clang','-Wno-override-module','-arch','arm64','-O3','-dynamiclib',
                    ll,'-o',work/'sort.dylib'],check=True)
    sort = ct.CDLL(str(work/'sort.dylib')).inspect_sort
    sort.argtypes = [ct.POINTER(u64),ct.c_size_t]
    sort.restype = None
    # Exercise a full joint period of the 3, 5, 6 and 8-key group sizes.
    sizes = [*range(121), 511, 2048, 2049, 8192, 65537]
    masks = [0, 0x11, 0x3ff000003ff, 0xffff0000ffff, 2**64-1]
    for n in sizes:
        for mask in masks:
            fixed = rng.getrandbits(64) & ~mask
            values = [fixed | (rng.getrandbits(64) & mask) for _ in range(n)]
            buf = (u64*n)(*values)
            sort(buf,n)
            assert list(buf) == sorted(values)
    print(len(sizes)*len(masks), 'LLVM sorting cases passed')

    bad = work/'corrupt.rtm'
    bad.write_bytes(data[:100] + bytes([data[100]^1]) + data[101:])
    for args in [[bad], [fixture,'--theorem',bad]]:
        proc = subprocess.run([here/'rattle','link',*args,'--entry','is_closed','-o',work/'bad'], capture_output=True)
        assert proc.returncode and not (work/'bad').exists()
    print('Corrupt MIR and mismatched theorem rejected')


if __name__ == '__main__':
    if len(sys.argv) == 3:
        count = int(sys.argv[2])
        entry(sys.argv[1])(None if count == 1 else (u32*3)(), count, 1)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            test(Path(tmp))
