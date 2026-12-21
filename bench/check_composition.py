"""Rebuild the Lean model and compare its evaluator with the linked library."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

import bob_mesh as mesh


def cases():
    yield 0, []
    yield 0, [(0, 0, 0)]
    yield 1, [(0, 0, 0)]
    yield 2, [(0, 0, 1)]  # Distinct edges with reverse membership but a self-loop.
    yield 3, [(0, 1, 2)]
    yield 3, [(0, 1, 2), (2, 1, 0)]
    yield 3, [(0, 1, 2), (0, 1, 2)]
    yield 3, [(0, 1, 2), (2, 1, 0), (0, 1, 2)]
    yield 3, [(0, 1, 2), (2, 1, 0), (0, 0, 0)]
    tetra = [(0, 2, 1), (0, 1, 3), (1, 2, 3), (2, 0, 3)]
    yield 4, tetra
    yield 3, tetra
    yield 4, tetra[:-1]
    yield 4, [tetra[0][::-1], *tetra[1:]]
    for offset in (256, 2**32-5):
        yield offset+4, [tuple(x+offset for x in t) for t in tetra]
    yield 2**32-1, [(0, 1, 2**32-2), (0, 2**32-2, 1)]
    yield 2**32-1, [(0, 1, 2**32-1), (0, 2**32-1, 1)]
    yield 65537, [(0, 1, 65536)]
    yield 65537, [(0, 1, 65536), (65536, 1, 0), (0, 1, 65536)]


def check(native):
    root = mesh.root
    lean = os.environ.get('LEAN') or shutil.which('lean') or root/'build/lean/bin/lean'
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, LEAN_PATH=tmp)

        def run(*args, data=''):
            proc = subprocess.run([lean, *args], cwd=root, env=env, text=True,
                                  input=data, stdout=subprocess.PIPE, timeout=120)
            if proc.returncode:
                raise RuntimeError(proc.stdout or f'Lean exited with {proc.returncode}')
            return proc.stdout

        if 'version 4.19.0,' not in run('--version'):
            raise ValueError('Expected Lean 4.19.0')
        for module in ('Radix', 'Scatter', 'Closure'):
            result = run('-DwarningAsError=true', '-o', Path(tmp)/(module+'.olean'),
                         root/'proofs'/(module+'.lean'))
        audit = Path(tmp)/'Audit.lean'
        names = ('Radix.dense_fits', 'Radix.scatter_bounds', 'Radix.runtime_correct',
                 'Closure.search_iff', 'Closure.isClosed_iff', 'Closure.checked_closure')
        statement = '''import Closure
example (scratch : Nat → Radix.Buffer) (n : Nat) (tris : List Closure.Triangle)
    (cap : tris.length ≤ (2^63-1)/24) :
    Radix.SortBounds (Closure.edges tris) scratch ∧
    (Closure.isClosed scratch n tris = true ↔ Closure.Closed n tris) :=
  Closure.checked_closure scratch n tris cap
'''
        audit.write_text(statement + ''.join(f'#print axioms {n}\n' for n in names))
        output = run(audit)
        for name in names:
            match = re.search(rf"'{re.escape(name)}' depends on axioms: \[([^\]]*)\]", output)
            if not match or set(match[1].split(', ')) - {'propext', 'Classical.choice', 'Quot.sound'}:
                raise ValueError(f'Unexpected proof dependencies for {name}: {output}')
        print(output, end='')
        inputs = list(cases())
        lines = ''.join(' '.join(map(str, [n, *mesh.buffer(faces)]))+'\n' for n, faces in inputs)
        answers = run('--run', root/'proofs/Run.lean', data=lines).splitlines()
        if len(answers) != len(inputs):
            raise ValueError(f'Unexpected model responses: {answers}')
        for (n, faces), answer in zip(inputs, answers):
            data = mesh.buffer(faces)
            actual = native(data, len(data), n)
            if str(actual).lower() != answer:
                raise ValueError(f'Model mismatch for {n}, {faces}: {actual} vs {answer}')
        print(f'{len(inputs)} Lean model / ARM64 comparisons passed')
