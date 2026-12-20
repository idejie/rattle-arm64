#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"/..
export HOME=$PWD RUSTUP_HOME=$PWD/rustup CARGO_HOME=$PWD/cargo TMPDIR=$PWD/tmp PATH=$PWD/cargo/bin:$PATH
export RATTLE_SRC=${RATTLE_SRC:-$PWD/upstream/rattle}
for v in lean_zip faster; do VARIANT=$v python3 bench/ports.py x86_64; done
python3 bench/check_ports.py x86_64 --render
cd build/bench/x86_64
chmod +x program.elf
timeout 5 ./program.elf
