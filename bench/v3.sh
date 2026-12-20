#!/bin/bash
set -eu
cd "$(dirname "$0")"/..
export HOME=$PWD TMPDIR=$PWD/tmp CARGO_HOME=$PWD/cargo RUSTUP_HOME=$PWD/rustup
export PATH=$PWD/cargo/bin:$PATH V3=yes PORT_DIR=rust-v3
VARIANT=faster python3 bench/ports.py x86_64
VARIANT=lean_zip python3 bench/ports.py x86_64
