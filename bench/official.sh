#!/bin/bash
set -eu
cd "$(dirname "$0")"/..
export HOME=$PWD TMPDIR=$PWD/tmp CARGO_HOME=$PWD/cargo RUSTUP_HOME=$PWD/rustup
export PATH=$PWD/bin:$CARGO_HOME/bin:$PATH
mkdir -p results
cd upstream/rattle
bz(){ bazel --host_jvm_args="-Djava.io.tmpdir=$TMPDIR" "$1" --jobs=12 "${@:2}"; }
bz test //examples/exprc/cli:run_test //examples/chunks/tests:all //examples/rounding/tests:all //examples/ray_tracer/demo:run_test //examples/ray_tracer/tests:verdict_test
python3 ../../bench/compare.py exprc
for v in faster lean-zip assembly; do
  bz build //examples/zlib:programs --define=variant="$v"
  python3 ../../bench/compare.py "$v"
done
bz build //examples/ray_tracer/demo //examples/ray_tracer/claim
python3 ../../bench/compare.py ray
