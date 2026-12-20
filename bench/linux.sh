#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export HOME=$PWD TMPDIR=$PWD/tmp CARGO_HOME=$PWD/cargo RUSTUP_HOME=$PWD/rustup
export PATH=$PWD/bin:$CARGO_HOME/bin:$PATH CARGO_BUILD_JOBS=12 RAYON_NUM_THREADS=12
mkdir -p tmp bin
if ! test -x bin/bazel; then
 curl --retry 3 -fsSL https://releases.bazel.build/9.3.1/release/bazel-9.3.1-linux-x86_64 -o bin/bazel
 chmod +x bin/bazel
fi
if ! test -x cargo/bin/rustup; then
 url=https://static.rust-lang.org/rustup/dist/x86_64-unknown-linux-gnu/rustup-init
 curl --retry 3 -fsSL "$url" -o rustup-init
 curl -fsSL "$url.sha256" | sha256sum -c -
 chmod +x rustup-init
 ./rustup-init -y --no-modify-path --profile minimal --default-toolchain nightly-2026-08-15
fi
test -d upstream || git clone --depth=1 https://github.com/anthropics/rattle upstream
test "$(git -C upstream rev-parse HEAD)" = 3237c1496bb7566637d2bacf51c67d8c984d4e56
(cd upstream/antt && rustup target add x86_64-unknown-linux-musl)
cd upstream/rattle
test -x build/rattle || ./bootstrap.sh
bazel --host_jvm_args="-Djava.io.tmpdir=$TMPDIR" build --jobs=12 //examples/exprc/cli //examples/chunks //examples/rounding //examples/ray_tracer/demo //examples/ray_tracer/claim //examples/zlib:programs --define=variant=faster
bazel --host_jvm_args="-Djava.io.tmpdir=$TMPDIR" test --jobs=12 //examples/...
