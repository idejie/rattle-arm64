#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
[[ $(uname -sm) = "Darwin arm64" ]] || { echo "Requires native Apple Silicon"; exit 1; }
if ! test -d upstream; then
    git clone --no-checkout https://github.com/anthropics/rattle upstream
    git -C upstream checkout --detach 3237c1496bb7566637d2bacf51c67d8c984d4e56
fi
source mac/env.sh
mkdir -p .mac-tools
if [[ ! -x $CARGO_HOME/bin/rustup ]]; then
    (
      cd .mac-tools
      url=https://static.rust-lang.org/rustup/dist/aarch64-apple-darwin/rustup-init
      curl -fsSL "$url" -o rustup-init
      curl -fsSL "$url.sha256" | shasum -a 256 -c -
      chmod +x rustup-init
      ./rustup-init -y --no-modify-path --profile minimal --default-toolchain nightly-2026-08-15
    )
fi
cd upstream/antt
cargo build --locked -p antt -p antt-core
file target/debug/antt{,-core}
