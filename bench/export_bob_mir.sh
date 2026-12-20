#!/usr/bin/env bash
# Run in the upstream rattle/ Bazel workspace after the positive Bob proof.
set -euo pipefail
dest=${1:?Pass an output directory}
pkg=bob_38c5000
checksums=$(dirname "$(realpath "$0")")/bob_kernel.sha256
[[ $(git rev-parse HEAD) == 3237c1496bb7566637d2bacf51c67d8c984d4e56 ]]
mkdir -p "$dest"
(
    cd "$pkg"
    sha256sum --check "$checksums"
)
bazel build "//$pkg/kernel:kernel" "//$pkg:bob_proved"
bazel-bin/rattle mir --crate-name kernel --threads 1 --output "$dest/kernel.rtm" \
    --interface bazel-bin/library/core/core.rti --interface bazel-bin/library/std/std.rti \
    "$pkg/kernel/src/lib.rt"
cp "bazel-bin/$pkg/kernel/kernel.theorem" "$dest/kernel.theorem"
sha256sum "$dest/kernel.rtm" "$dest/kernel.theorem"
python3 - "$pkg/kernel/src/lib.rt" "$dest/kernel.rtm" "$dest/kernel.theorem" <<'PY'
import hashlib
import json
from pathlib import Path
import sys

source, mir, theorem = map(Path, sys.argv[1:])
receipt = {'crate': 'kernel'}
for name, path in [('source', source), ('mir', mir), ('theorem', theorem)]:
    receipt[name+'_sha256'] = hashlib.sha256(path.read_bytes()).hexdigest()
Path(str(mir)+'.json').write_text(json.dumps(receipt, indent=2)+'\n')
PY
