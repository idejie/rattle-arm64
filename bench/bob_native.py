"""Check pinned proof inputs and compare unmodified Bob with the adapter and Rust."""
import argparse
import ctypes as ct
import hashlib
import json
from pathlib import Path
import subprocess
import sys

import bob_mesh as mesh

root = mesh.root
out = root/'build/mir'


def check_sources(bob):
    files = (root/'bench/bob_kernel.sha256').read_text().splitlines()
    expected = {}
    for line in files:
        digest, name = line.split()
        if hashlib.sha256((bob/name).read_bytes()).hexdigest() != digest:
            raise ValueError(f'Changed proof input: {name}')
        expected[name] = digest
    return expected['kernel/src/lib.rt']


def compile_entry(bob, level, digest, theorem=None):
    if theorem and hashlib.sha256(theorem.read_bytes()).hexdigest() != (
            '0849990985e224ee27b90f0e2437c8b95652dbe56688377818d428ced5d2e9d1'):
        raise ValueError('Unexpected benchmark theorem')
    path = out/f'native{level}.dylib'
    subprocess.run([root/'mac/rattle', 'library', bob/'kernel/src/lib.rt',
                    *(['--theorem', theorem] if theorem else []), '--official-mir', root/'mac/fixtures/bob/kernel.rtm',
                    '--entry', 'is_closed', '--port-x86-linux', '-O'+level, '-o', path], check=True)
    report = json.loads(Path(str(path)+'.json').read_text())
    if report['source_sha256'] != digest or report['binary_sha256'] != hashlib.sha256(path.read_bytes()).hexdigest():
        raise ValueError('Input or library changed during build')
    if not report['source_checked'] or (theorem and not report['theorem_table_matched']):
        raise ValueError('Missing MIR provenance')
    if 'libc++' in subprocess.check_output(['otool', '-L', path], text=True):
        raise ValueError('Unexpected C++ linkage')
    return load_native(path)


def load_native(path):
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
    parser.add_argument('--theorem', type=Path)
    parser.add_argument('--previous', type=Path, help='Optional prior local library for comparison')
    parser.add_argument('--check-composition', action='store_true',
                        help='Require the ARM checks, Lean proofs and model comparisons')
    parser.add_argument('--check-arm', action='store_true',
                        help='Require closure and radix transition checks plus arithmetic obligations')
    parser.add_argument('--inspect', action='store_true')
    parser.add_argument('obj', nargs='*', type=Path)
    args = parser.parse_args()
    if args.check_composition:
        args.check_arm = True
    if args.check_arm and not args.theorem:
        parser.error('--check-arm requires --theorem')
    out.mkdir(parents=True, exist_ok=True)
    digest = check_sources(args.bob)
    fast = compile_entry(args.bob, '3', digest, args.theorem)
    if args.check_arm:
        for script in ('rtm_arm_check.py', 'rtm_sort_check.py', 'bob_native_proof.py'):
            inputs = [] if script == 'bob_native_proof.py' else [out/'native3.dylib']
            subprocess.run([sys.executable, root/'bench'/script, *inputs], check=True)
    if args.check_composition:
        import check_composition
        check_composition.check(fast, out/'native3.dylib')
    if args.inspect:
        if not args.obj:
            parser.error('Please specify at least one OBJ file')
        for path in args.obj:
            faces, n = mesh.read_obj(path)
            data = mesh.buffer(faces)
            print(json.dumps(dict(file=str(path), vertices=n, triangles=len(faces),
                                  closed=fast(data, len(data), n))))
    else:
        slow = compile_entry(args.bob, '0', digest, args.theorem)
        mesh.build(args.bob, False)
        versions = {'native0': slow, 'native3': fast}
        if args.previous:
            versions['previous'] = load_native(args.previous)
        mesh.compare(args.obj, versions, out/'timings.json')
    check_sources(args.bob)
