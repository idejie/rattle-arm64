#!/bin/bash
set -euo pipefail
source "$(dirname "$0")/remote.sh"
cd "$(dirname "$0")"/..
mkdir -p build/official/bin
ssh -o BatchMode=yes -o ConnectTimeout=15 "$RATTLE_SSH_HOST" "cd $RATTLE_REMOTE_DIR/upstream/rattle/bazel-bin/examples && tar -czhf - exprc/cli/cli chunks/tests/tests.o3 rounding/tests/hard.o3 ray_tracer/demo/demo ray_tracer/claim/claim zlib/compress/compress zlib/decompress/decompress zlib/benchmark/drivers/rattle/driver" | tar xzf - -C build/official/bin
file build/official/bin/ray_tracer/demo/demo
