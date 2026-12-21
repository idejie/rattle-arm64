"""Rebuild the Lean model and compare its evaluator with the linked library."""
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

import arm_steps
import bob_mesh as mesh
from linked_lean import certificate, extract, proposals, witnesses, words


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


def check(native, library):
    root = mesh.root
    lean = os.environ.get('LEAN') or shutil.which('lean') or root/'build/lean/bin/lean'
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, LEAN_PATH=tmp)

        def run(*args, data='', timeout=300):
            proc = subprocess.run([lean, *args], cwd=root, env=env, text=True,
                                  input=data, stdout=subprocess.PIPE, timeout=timeout)
            if proc.returncode:
                raise RuntimeError(proc.stdout or f'Lean exited with {proc.returncode}')
            return proc.stdout

        if 'version 4.19.0,' not in run('--version'):
            raise ValueError('Expected Lean 4.19.0')
        for module in ('Radix', 'Scatter', 'Closure', 'A64', 'A64Scan', 'A64Pairs',
                       'A64Data', 'A64Schedule', 'A64Groups', 'A64Neon', 'A64Sort',
                       'A64Heap', 'A64Function', 'A64Shell', 'A64Step', 'A64Blocks',
                       'A64Run', 'A64Short', 'A64Return', 'A64Validate', 'A64Tail', 'A64Prefix',
                       'A64Budget', 'A64CountMem', 'A64CountStep', 'A64CountGroup',
                       'A64CountLoop', 'A64Count', 'A64Meter', 'A64CountBudget',
                       'A64ScatterMem', 'A64ScatterStep', 'A64ScatterGroup', 'A64ScatterLoop',
                       'A64ScatterPass', 'A64Scatter', 'A64ScatterReplay',
                       'A64MaskBlock', 'A64MaskLoop', 'A64MaskPass', 'A64Mask',
                       'A64Handoff', 'A64Transfer', 'A64Dispatch', 'A64Route', 'A64Enter',
                       'A64Batch', 'A64Store', 'A64Bypass', 'A64Pass', 'A64Quiet', 'A64Reset',
                       'A64Head', 'A64Launch', 'A64Chain', 'A64First', 'A64Select',
                       'A64Alloc', 'A64Boot', 'A64Start', 'A64Connect', 'A64Pipeline',
                       'A64Series', 'A64Loops', 'A64Prologue', 'A64Reload', 'A64Cleanup',
                       'A64Whole', 'A64Refinement', 'A64Failure', 'A64Outcome', 'A64Slice',
                       'A64MeshEntry', 'A64MeshRange', 'A64EdgeStep', 'A64EdgeLoop',
                       'A64EdgeAlloc', 'A64MeshEdges', 'A64MeshReplay', 'A64PassReplay', 'A64BoundaryReplay'):
            run('-DwarningAsError=true', '-o', Path(tmp)/(module+'.olean'),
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
        linked = Path(tmp)/'Linked.lean'
        digest = hashlib.sha256(library.read_bytes()).hexdigest()
        parts = extract(library)
        proposal = Path(tmp)/'Proposals.lean'
        proposal.write_text(proposals(parts))
        ops = witnesses(run(proposal))
        image = arm_steps.machine(library)
        code = arm_steps.step_proofs(image, parts) + arm_steps.mesh_entry(library, image)
        proof = certificate(parts, ops, code)
        linked.write_text(f'-- Mach-O SHA256 {digest}\n' + proof)
        output = run(audit) + run('-s65536', f'--root={tmp}', '-DwarningAsError=true', '-o',
                                  Path(tmp)/'Linked.olean', linked, timeout=600)
        names += ('Linked.sorted', 'Linked.checked', 'Linked.function_result',
                  'Linked.sort_outcome', 'Linked.mesh_entry', 'Linked.mesh_reject', 'Linked.mesh_range',
                  'Linked.mesh_edges', 'Linked.mesh_prefix',
                  'Linked.machine_result', 'Linked.sort_refinement',
                  'Linked.loops_result', 'Linked.pipeline', 'Linked.pair_result',
                  'Linked.pass_result', 'Linked.passes_valid', 'Linked.mask_result',
                  'Linked.count_result', 'Linked.scatter_result', 'Linked.execution_bound',
                  'A64.ISA.scheduled_execution', 'A64.ISA.inspect_eq', 'A64.ISA.run_mono',
                  'Linked.scan_result', 'Linked.short_result', 'Linked.tail_result',
                  'Linked.validated_result', 'Linked.checked_simulation')
        for name in names:
            match = re.search(rf"'{re.escape(name)}' depends on axioms: \[([^\]]*)\]", output)
            if not match or set(match[1].split(', ')) - {'propext', 'Classical.choice', 'Quot.sound'}:
                raise ValueError(f'Unexpected proof dependencies for {name}: {output}')
        print(output, end='')
        sample = Path(tmp)/'Replay.lean'
        sample.write_text('import Linked\nimport A64ScatterReplay\nimport A64BoundaryReplay\nimport A64MeshReplay\n'
                          '#eval A64.ISA.Mask.replay Linked.bare Linked.masks\n'
                          '#eval A64.ISA.Pass.replay Linked.image Linked.passes Linked.bridges\n'
                          '#eval A64.ISA.Pass.Loops.replay Linked.image Linked.loops\n'
                          '#eval A64.ISA.Body.replay Linked.image Linked.body\n'
                          '#eval A64.ISA.replayFaults Linked.image Linked.body Linked.fault\n'
                          '#eval A64.ISA.Mesh.replayPrefix Linked.caller Linked.builder Linked.rangeCode\n'
                          '#eval A64.ISA.Mesh.replay Linked.callerProgram Linked.meshCode\n'
                          '#eval A64.ISA.Scatter.replayAll Linked.image Linked.scatters\n'
                          + arm_steps.regression(image))
        actual = run('-s65536', sample)
        if '31 mask paths passed' not in actual or '96 composed pass paths passed' not in actual or \
                '24 allocator paths passed' not in actual or \
                '52 mesh prefix paths passed' not in actual or \
                '12 slice entry paths passed' not in actual or \
                '9 boundary mutations' not in actual or \
                '22 entry-to-caller paths passed' not in actual or \
                '24 full loop schedules passed' not in actual or \
                '72 inter-pass paths passed' not in actual or \
                '32 stable scatter replays passed' not in actual or \
                '64 scatter mutations' not in actual or 'PC execution and fault checks passed' not in actual:
            raise ValueError('missing raw execution checks')
        print(actual, end='')
        for kind in ('rotation', 'back_edge', 'duplicate_exit', 'histogram_store',
                     'count_increment', 'scatter_value', 'neon_lane', 'horizontal_lane'):
            bad = [list(group) for group in parts]
            if kind == 'rotation':
                bad[0][-1] ^= 1 << 10
            elif kind == 'back_edge':
                pc, w = bad[1][-1]
                bad[1][-1] = (pc, w ^ (1 << 5))
            elif kind == 'duplicate_exit':
                pc, w = bad[-1][-1]
                bad[-1][-1] = (pc, w ^ (1 << 5))
            elif kind == 'horizontal_lane':
                bad[-2][3] ^= 1 << 11
            else:
                group, mask, opcode, bit = {
                    'histogram_store': (8, 0xffe0fc00, 0xf8206800, 0),
                    'count_increment': (6, 0xfffffc00, 0x91000400, 5),
                    'scatter_value': (9, 0xffe0ffe0, 0xf8207a80, 1),
                    'neon_lane': (4, 0xffe0fc00, 0x4ea01c00, 5),
                }[kind]
                idx = next(i for i, (_, w) in enumerate(bad[group]) if w & mask == opcode)
                pc, w = bad[group][idx]
                bad[group][idx] = (pc, w ^ (1 << bit))
            mutation = Path(tmp)/'Mutated.lean'
            # Regenerate even the proposed witnesses for valid alternative encodings.
            mutated_ops = ops
            if kind in ('count_increment', 'scatter_value'):
                proposal.write_text(proposals(bad))
                mutated_ops = witnesses(run(proposal))
            mutation.write_text(certificate(bad, mutated_ops))
            rejected = subprocess.run([lean, mutation], cwd=root, env=env, capture_output=True,
                                      text=True, timeout=120)
            expected = "tactic 'rfl' failed" if mutated_ops is not ops else "tactic 'decide' proved"
            if not rejected.returncode or expected not in rejected.stdout:
                raise ValueError(f'expected Lean to reject {kind}: '+rejected.stdout[:800])
            print('Lean rejected', kind)
        for kind, old, new in [('reciprocal', 0xf2955568, 0xf2955548),
                               ('frame_restore', 0xa8c567fa, 0xa8c467fa),
                               ('runtime_free', 2**33+4, 2**33+2)]:
            shell = list(parts[-3])
            shell[shell.index(old)] = new
            mutation.write_text('import A64Shell\nopen A64.Data\nset_option maxRecDepth 4096\n'
                                'set_option maxHeartbeats 2000000\n'
                                f'example : {words(shell)} = expectedShell := by decide\n')
            rejected = subprocess.run([lean, mutation], cwd=root, env=env, capture_output=True,
                                      text=True, timeout=120)
            if not rejected.returncode or "tactic 'decide' proved" not in rejected.stdout:
                raise ValueError(f'expected Lean to reject {kind}: '+rejected.stdout[:600])
            print('Lean rejected', kind)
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
        if parts != extract(library) or digest != hashlib.sha256(library.read_bytes()).hexdigest():
            raise ValueError('linked code changed during verification')
        Path(str(library)+'.lean').write_text(linked.read_text())
