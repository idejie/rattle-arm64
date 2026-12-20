"""Compile an ARM64 mesh checker and compare with Bob's algorithm built by Rust."""
import argparse
import ctypes as ct
import hashlib
import itertools
import json
import random
import re
import statistics
import subprocess
import time
from pathlib import Path

root = Path(__file__).resolve().parents[1]
out = root/'build/mesh'
u32 = ct.c_uint32


def build(bob, inspect):
    out.mkdir(parents=True, exist_ok=True)
    data = (bob/'kernel/src/lib.rt').read_bytes()
    if hashlib.sha256(data).hexdigest() != '7dec759af4df9a3346fc1c6e79d62a49c5458e0cafd6e0fac73f6f88ca4b9f56':
        raise ValueError('Expected Bob 38c5000 kernel')
    src = data.decode()
    edges = src[src.index('#[total]'):src.index('/// The three')]
    (out/'check.rt').write_text(edges + (root/'bench/bob_mesh.rt').read_text())
    subprocess.run([root/'mac/rattle', 'build', out/'check.rt', '-O3', '-o', out/'check'], check=True)
    ir = (out/'check.ll').read_text().split('define i32 @main()')[0]
    for signature in ['rt6(i64 %a0, ptr %a1, ptr %a2, i64 %a3, i32 %a4)',
                      'rt8(i64 %a0, ptr %a1, i64 %a2)']:
        decl = 'define internal i8 @' + signature
        if ir.count(decl) != 1:
            raise ValueError('Unexpected MIR callback ABI')
        ir = ir.replace(decl, 'define hidden i8 @' + signature)
    triple = subprocess.check_output(['clang', '-dumpmachine'], text=True).strip()
    (out/'mesh.ll').write_text(f'target triple = "{triple}"\n' + ir)
    for level in (('3',) if inspect else ('0', '3')):
        subprocess.run(['clang++', '-std=c++17', '-arch', 'arm64', '-Wno-override-module',
                        '-O'+level, '-flto', '-dynamiclib', out/'mesh.ll', root/'bench/bob_mesh.cpp',
                        '-o', out/f'arm{level}.dylib'], check=True)

    if inspect:
        return

    # Preserve the unadapted algorithm as a differential reference.
    kernel = src[src.index('#[total]'):src.index('// The glTF binary container')]
    rust = re.sub(r'^(#\[total\]|    ensures .*|///.*)\n', '', kernel, flags=re.M)
    (out/'reference.rs').write_text(rust + """
#[no_mangle]
pub unsafe extern "C" fn mesh_closed(data: *const u32, count: usize, vertices: u32) -> i32 {
    let tris = std::slice::from_raw_parts(data.cast::<[u32; 3]>(), count / 3);
    is_closed(tris, vertices) as i32
}
""")
    subprocess.run(['rustc', '--edition=2021', '--crate-type=cdylib', '-Copt-level=3',
                    '-Coverflow-checks=yes', out/'reference.rs', '-o', out/'rust.dylib'], check=True)


def load(name):
    f = ct.CDLL(str(out/(name+'.dylib'))).mesh_closed
    f.argtypes = [ct.POINTER(u32), ct.c_size_t, u32]
    f.restype = ct.c_int
    return f


def buffer(faces):
    return (u32 * (3*len(faces)))(*itertools.chain.from_iterable(faces))


def read_obj(path):
    faces, vertices = [], 0
    for line in path.read_text().splitlines():
        fields = line.partition('#')[0].split()
        if fields[:1] == ['v']:
            vertices += 1
        elif fields[:1] == ['f']:
            ids = tuple(int(x.split('/')[0])-1 for x in fields[1:])
            if len(ids) < 3 or any(i < 0 or i >= 2**32 for i in ids):
                raise ValueError('Expected faces with positive 32-bit OBJ indices')
            # Fan triangulation preserves the boundary of Bob's convex faces.
            for i in range(1, len(ids)-1):
                faces.append((ids[0], ids[i], ids[i+1]))
    if not faces or vertices >= 2**32:
        raise ValueError('Expected a nonempty 32-bit mesh')
    return faces, vertices


def compare(paths, extra=None, timings=out/"timings.json"):
    functions = {name: load(name) for name in ('arm0', 'arm3', 'rust')}
    functions.update(extra or {})
    cases = 0

    def check(faces, n, expected=None):
        nonlocal cases
        data = buffer(faces)
        result = {k: f(data, len(data), n) for k, f in functions.items()}
        if len(set(result.values())) != 1 or result['rust'] not in (0, 1) or (
                expected is not None and result['rust'] != expected):
            raise AssertionError((faces[:6], n, expected, result))
        cases += 1
        return result['rust']

    tetra = [(0, 2, 1), (0, 1, 3), (1, 2, 3), (2, 0, 3)]
    check([], 0, True)
    check(tetra, 4, True)
    check(tetra, 3, False)
    check(tetra[:-1], 4, False)
    check(tetra + tetra[:1], 4, False)
    check([tetra[0][::-1]] + tetra[1:], 4, False)
    check([(1, 1, 1)], 2, False)
    check([(0, 1, 2**32-1)], 2**32-1, False)
    for ids in itertools.product(range(4), repeat=6):
        check([ids[:3], ids[3:]], 4)
    rng = random.Random(420)
    for _ in range(1000):
        size = rng.randrange(1, 18)
        faces = [tuple(v+4*i for v in face) for i in range(size) for face in tetra]
        rng.shuffle(faces)
        check(faces, size*4, True)
        faces.pop()
        check(faces, size*4, False)
    for path in paths:
        faces, n = read_obj(path)
        closed = check(faces, n)
        print(path.name, len(faces), 'triangles, closed:', bool(closed))
        if closed:
            check(faces[:-1], n, False)
            check(faces + faces[:1], n, False)
    print(cases, 'mesh comparisons passed')
    faces = [tuple(v+4*i for v in face) for i in range(2500) for face in tetra]
    rng.shuffle(faces)
    data = buffer(faces)
    times = {'arm3': [], 'rust': []}
    if extra:
        times['native3'] = []
        if 'previous' in extra:
            times['previous'] = []
        # Exercise dense sort, sparse fallback and duplicates on larger buffers.
        check(faces, 10000, True)
        check(faces[:-1], 10000, False)
        check(faces + faces[:1], 10000, False)
        check([tuple(v+2**32-10001 for v in face) for face in faces], 2**32-1, True)
        spaced = [tuple(v*400003 for v in face) for face in faces]
        check(spaced, 2**32-1, True)
        print(cases, 'including large meshes')
    def measure(buffer_data, vertex_count, title):
        samples = {name: [] for name in times}
        names = list(samples)
        for i in range(10):
            offset = i % len(names)
            for name in names[offset:] + names[:offset]:
                start = time.perf_counter_ns()
                value = functions[name](buffer_data, len(buffer_data), vertex_count)
                elapsed = (time.perf_counter_ns()-start)/1e6
                if value != 1:
                    raise AssertionError('Benchmark mesh rejected')
                if i:
                    samples[name].append(elapsed)
        print(title, 'median ms:', {k: statistics.median(v) for k, v in samples.items()})
        return samples

    report = measure(data, 10000, '10,000 triangles')
    if extra:
        sparse = buffer([tuple(v+2**32-10001 for v in face) for face in faces])
        report = {'dense': report, 'high_ids': measure(sparse, 2**32-1, 'High vertex IDs'),
                  'sparse': measure(buffer(spaced), 2**32-1, 'Sparse vertex IDs')}
    timings.write_text(json.dumps(report, indent=2) + '\n')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bob', type=Path, default=root.parent/'bob')
    parser.add_argument('obj', nargs='*', type=Path)
    parser.add_argument('--inspect', action='store_true', help='Build only the ARM64 checker and inspect OBJ files')
    args = parser.parse_args()
    if args.inspect and not args.obj:
        parser.error('--inspect requires an OBJ file')
    build(args.bob, args.inspect)
    if args.inspect:
        checker = load('arm3')
        for path in args.obj:
            faces, n = read_obj(path)
            data = buffer(faces)
            result = checker(data, len(data), n)
            if result < 0:
                raise RuntimeError('Unable to allocate mesh buffer')
            print(json.dumps(dict(file=str(path), vertices=n, triangles=len(faces), closed=bool(result))))
    else:
        compare(args.obj)
