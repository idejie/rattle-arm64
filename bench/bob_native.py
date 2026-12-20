"""Check pinned proof inputs and compare unmodified Bob with the adapter and Rust."""
import argparse
import ctypes as ct
import hashlib
import json
from pathlib import Path
import subprocess

import bob_mesh as mesh

root = mesh.root
out = root/'build/p0'


def check_sources(bob):
    files = (root/'bench/bob_kernel.sha256').read_text().splitlines()
    expected = {}
    for line in files:
        digest, name = line.split()
        if hashlib.sha256((bob/name).read_bytes()).hexdigest() != digest:
            raise ValueError(f'Changed proof input: {name}')
        expected[name] = digest
    return expected['kernel/src/lib.rt']


def compile_entry(bob, level, digest):
    path = out/f'native{level}.dylib'
    subprocess.run([root/'mac/rattle', 'library', bob/'kernel/src/lib.rt',
                    '--entry', 'is_closed', '--port-x86-linux', '-O'+level, '-o', path], check=True)
    report = json.loads(Path(str(path)+'.json').read_text())
    if report['source_sha256'] != digest or report['binary_sha256'] != hashlib.sha256(path.read_bytes()).hexdigest():
        raise ValueError('Input or library changed during build')
    if set(report['contracts']) != {'in_range', 'edges', 'contains', 'pack', 'flip', 'is_closed'} or not all(report['contracts'].values()):
        raise ValueError('Missing kernel contracts')
    if subprocess.check_output(['lipo', '-archs', path]).strip() != b'arm64':
        raise ValueError('Expected native ARM64')
    fn = ct.CDLL(str(path)).rattle_entry
    fn.argtypes = [ct.POINTER(mesh.u32), ct.c_size_t, mesh.u32]
    fn.restype = ct.c_bool

    def call(data, count, vertices):
        if count % 3 or count != len(data):
            raise ValueError('Expected complete triangles')
        return fn(data, count // 3, vertices)

    return call


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bob', type=Path, default=root.parent/'bob')
    parser.add_argument('--inspect', action='store_true')
    parser.add_argument('obj', nargs='*', type=Path)
    args = parser.parse_args()
    out.mkdir(parents=True, exist_ok=True)
    digest = check_sources(args.bob)
    fast = compile_entry(args.bob, '3', digest)
    if args.inspect:
        if not args.obj:
            parser.error('Please specify at least one OBJ file')
        for path in args.obj:
            faces, n = mesh.read_obj(path)
            data = mesh.buffer(faces)
            print(json.dumps(dict(file=str(path), vertices=n, triangles=len(faces),
                                  closed=fast(data, len(data), n))))
    else:
        slow = compile_entry(args.bob, '0', digest)
        mesh.build(args.bob, False)
        mesh.compare(args.obj, {'native0': slow, 'native3': fast}, out/'timings.json')
    check_sources(args.bob)
