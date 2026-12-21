"""Run the optional online proof export regression from an Apple Silicon Mac."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile


def test(work, frontend):
    here = Path(__file__).resolve().parent
    source = here/'fixtures/generic/quantities.rt'
    compiler = [sys.executable, here/'rattle']
    export = [*compiler, 'export', '--crate', 'quantities', '--auto-proof', *frontend]
    mir = work/'unit.rtm'
    subprocess.run([*export, source, '-o', mir], check=True)
    assert mir.read_bytes() == source.with_suffix('.rtm').read_bytes()
    proof = work/'unit.rtm.theorem'
    library = work/'unit.dylib'
    build = [*compiler, 'library', source, '--official-mir', mir, '--theorem', proof,
             '--prove-contract', '-O3', '-o', library]
    subprocess.run(build, check=True)
    report = json.loads((work/'unit.dylib.json').read_text())
    assert report['source_checked'] and report['theorem_table_matched']
    assert report['contract_equivalence']['result'] == report['scalar_equivalence']['result'] == 'unsat'
    assert report['verified'] is False
    original = library.read_bytes()
    with proof.open('ab') as f:
        f.write(b'x')
    changed = subprocess.run(build, capture_output=True)
    assert changed.returncode and b'original --theorem' in changed.stderr
    assert library.read_bytes() == original

    bad = work/'bad.rt'
    bad.write_text(source.read_text().replace('65536 + b', '65535 + b'))
    failure = subprocess.run([*export, bad, '-o', work/'bad.rtm'], capture_output=True)
    assert failure.returncode and b'`combine` has goals' in failure.stderr, failure.stderr[-2000:]
    assert not list(work.glob('bad.rtm*'))
    print('Proof export, machine equivalence and two negative checks passed')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--host', required=True)
    parser.add_argument('--frontend', required=True)
    parser.add_argument('--bazel')
    parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        test(Path(tmp), sys.argv[1:])
