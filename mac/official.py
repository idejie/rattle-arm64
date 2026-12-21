"""Export one source file with an upstream Rattle workspace, locally or over SSH."""
import hashlib
import json
from pathlib import Path
import re
import shlex
import subprocess
import tempfile

from backend import require
from rtm import Module, VERSION


# The remote shell receives only quoted workspace and crate parameters.
# The file itself goes over stdin, never into command text.
SCRIPT = """set -eu
cd -- "$1"
if [ "$3" = proof ]; then
  tmp=$(mktemp -d mir_export_XXXXXXXX)
else
  tmp=$(mktemp -d)
fi
trap 'rm -rf -- "$tmp"' EXIT
cat > "$tmp/lib.rt"
bazel-bin/rattle mir --crate-name "$2" --threads 1 --output "$tmp/unit.rtm" \\
  --interface bazel-bin/library/core/core.rti --interface bazel-bin/library/std/std.rti \\
  "$tmp/lib.rt" >&2
if [ "$3" = proof ]; then
  mkdir "$tmp/src" "$tmp/proofs"
  mv "$tmp/lib.rt" "$tmp/src/lib.rt"
  echo 'pub from Rattle.core.specs.Lemmas.Auto use auto as default_tactic' > "$tmp/proofs/Lib.antt"
  echo 'load("//bazel:rules.bzl", "rattle_library")' > "$tmp/BUILD.bazel"
  printf 'rattle_library(name="%s", deps=["//library/std"])\\n' "$2" >> "$tmp/BUILD.bazel"
  "$4" build "//$tmp:$2" >&2
  wc -c < "$tmp/unit.rtm"
  cat "$tmp/unit.rtm" "bazel-bin/$tmp/$2.theorem"
else
  cat "$tmp/unit.rtm"
fi
"""


def export(source, out, workspace, host, crate, auto_proof=False, bazel=None):
    require(workspace and Path(workspace).is_absolute(), 'give an absolute --frontend workspace')
    require(re.fullmatch('[a-zA-Z_][a-zA-Z_0-9]*', crate), 'invalid crate name')
    receipt = Path(str(out)+'.json')
    theorem = Path(str(out)+'.theorem')
    require(source.resolve() not in (out.resolve(), receipt.resolve(), theorem.resolve()),
            'source/output conflict')
    require(not bazel or (auto_proof and Path(bazel).is_absolute()),
            '--bazel needs --auto-proof and an absolute path')
    cmd = ['bash', '-c', SCRIPT, 'export', workspace, crate,
           'proof' if auto_proof else 'mir', bazel or 'bazel']
    if host:
        require(not host.startswith('-'), 'invalid SSH host')
        cmd = ['ssh', '-o', 'BatchMode=yes', '--', host, shlex.join(cmd)]
    data = source.read_bytes()
    result = subprocess.run(cmd, input=data, stdout=subprocess.PIPE)
    require(result.returncode == 0, f'upstream export failed with status {result.returncode}')
    mir = result.stdout
    if auto_proof:
        length, stream = mir.split(b'\n', 1)
        size = int(length)
        mir, proof = stream[:size], stream[size:]
    module = Module(mir)
    record = dict(crate=crate, source_sha256=hashlib.sha256(data).hexdigest(),
                  mir_sha256=hashlib.sha256(mir).hexdigest())
    if auto_proof:
        require(proof.startswith(VERSION+b'proof\n') and proof.count(module.table) == 1,
                'upstream proof does not match the exported MIR')
        record['theorem_sha256'] = hashlib.sha256(proof).hexdigest()
    with tempfile.TemporaryDirectory(dir=out.parent) as temp:
        path = Path(temp)/'unit'
        path.write_bytes(mir)
        meta = Path(temp)/'receipt'
        meta.write_text(json.dumps(record, indent=2)+'\n')
        if auto_proof:
            artifact = Path(temp)/'proof'
            artifact.write_bytes(proof)
            artifact.replace(theorem)
        path.replace(out)
        meta.replace(receipt)
    print('Exported', len(module.names), 'functions to', out)
