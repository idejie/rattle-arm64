"""Build Bob's original edge functions, check linked ARM64 code and time calls."""
import hashlib
import json
import re
import statistics
import subprocess
import sys
from pathlib import Path

import z3

root = Path(__file__).resolve().parents[1]
out = root / 'build/bob-edges'


def output(*args):
    return subprocess.check_output(args, text=True).strip()


def pinned(path, digest):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f'Expected Bob 38c5000 content in {path}')
    return data.decode()


def verify(binary):
    symbols = {name: int(addr, 16) for addr, name in re.findall(
        r'^([0-9a-f]+) T (_rt[23])$', output('nm', '-n', binary), re.M)}
    words = {}
    for line in output('otool', '-t', binary).splitlines():
        if re.fullmatch(r'[0-9a-f]{16}(?:\s+[0-9a-f]{8})+\s*', line):
            addr, *ops = line.split()
            for i, op in enumerate(ops):
                words[int(addr, 16) + 4*i] = op

    # Accept only the exact instructions modeled below, including RET.
    for name, expected in {'_rt2': ['2a0103e8', 'aa008100', 'd65f03c0'],
                           '_rt3': ['93c08000', 'd65f03c0']}.items():
        actual = [words[symbols[name] + 4*i] for i in range(len(expected))]
        if actual != expected:
            raise ValueError(f'Unmodeled instructions for {name}: {actual}')

    x0, x1 = z3.BitVecs('x0 x1', 64)
    low = lambda x: z3.ZeroExt(32, z3.Extract(31, 0, x))
    widen = lambda x: z3.ZeroExt(64, x)
    base = 1 << 32
    # Pinned natural-number definitions fit exactly in these 128-bit expressions.
    pack_spec = widen(low(x0))*base + widen(low(x1))
    flip_spec = z3.URem(widen(x0), base)*base + z3.UDiv(widen(x0), base)
    for name, result, spec, expected in [
        ('pack', low(x1) | (x0 << 32), pack_spec, z3.unsat),  # mov w8,w1 + orr
        ('flip', z3.RotateRight(x0, 32), flip_spec, z3.unsat),  # ror x0,x0,#32
        ('wrong rotation', z3.RotateRight(x0, 31), flip_spec, z3.sat),
    ]:
        solver = z3.Solver()
        solver.add(widen(result) != spec)
        answer = solver.check()
        print(name, 'counterexample:', answer)
        if answer != expected:
            raise ValueError(name)


def main(kernel):
    out.mkdir(parents=True, exist_ok=True)
    src = pinned(kernel/'src/lib.rt', '7dec759af4df9a3346fc1c6e79d62a49c5458e0cafd6e0fac73f6f88ca4b9f56')
    pinned(kernel/'specs/Lib.antt', '8763380f3840fba212a194f60f62697107779b77e60b0c1b86da86f22511a63f')
    edges = src[src.index('#[total]'):src.index('/// The three')]
    (out/'edges.rt').write_text(edges + 'fn main() -> u8 { flip(pack(3, 5)) as u8 }\n')
    subprocess.run([root/'mac/rattle', 'build', out/'edges.rt', '-O3', '-o', out/'edges'], check=True)
    if subprocess.run([out/'edges']).returncode != 3:
        raise ValueError('Entry point failed')
    ir = (out/'edges.ll').read_text().split('define i32 @main()')[0]
    (out/'export.ll').write_text(ir.replace('define internal ', 'define '))
    rust = re.sub(r'^(#\[.*|    ensures .*|///.*)\n', '', edges, flags=re.M)
    (out/'edges.rs').write_text(rust.replace('pub fn', '#[no_mangle]\npub extern "C" fn'))
    output('rustc', '--edition=2021', '--crate-type=lib', '--emit=obj', '-Copt-level=3',
           '-Coverflow-checks=yes', '-Cpanic=abort', out/'edges.rs', '-o', out/'rust.o')
    names = ['rattle-O0', 'rattle-O3', 'rust']
    for name in names:
        args = [out/'rust.o']
        if name != 'rust':
            output('clang', '-Wno-override-module', name[-3:], '-c', out/'export.ll', '-o', out/'rt.o')
            args = ['-Dpack=rt2', '-Dflip=rt3', out/'rt.o']
        output('clang', '-O3', root/'bench/bob_edges.c', *args, '-o', out/name)
    verify(out/'rattle-O3')
    runs = {name: [] for name in names}
    checksums = set()
    for i in range(10):
        for name in names if i % 2 == 0 else reversed(names):
            pack, flip, checksum = output(out/name).split()
            checksums.add(checksum)
            if i:
                runs[name].append([float(pack), float(flip)])
    if len(checksums) != 1:
        raise ValueError('Timing checksums differ')
    medians = {k: list(map(statistics.median, zip(*v))) for k, v in runs.items()}
    report = dict(cpu=output('sysctl', '-n', 'machdep.cpu.brand_string'),
                  macOS=output('sw_vers', '-productVersion'), rust=output('rustc', '--version'),
                  clang=output('clang', '--version').splitlines()[0], z3=z3.get_version_string(),
                  columns=['pack_ns_per_call', 'flip_ns_per_call'], median=medians, samples=runs)
    (out/'results.json').write_text(json.dumps(report, indent=2) + '\n')
    print(medians)


if __name__ == '__main__':
    main(Path(sys.argv[1] if len(sys.argv) > 1 else root.parent/'bob')/'kernel')
