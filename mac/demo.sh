#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
source mac/env.sh
out=.mac-tools/demo
mkdir -p "$out"
# Only the upstream Rust dialect example. Its entry returns a byte, unlike Rust main.
src=upstream/rattle/tests/dialect/varint/src/main.rt
grep -Fxq '#![dialect(Rust)]' "$src"
grep -Fxq 'fn main() -> u8 {' "$src"
sed -e '/^#!\[dialect(Rust)\]$/d' -e 's/^fn main() -> u8 {/fn sample() -> u8 {/' "$src" > "$out/varint.rs"
echo 'fn main() { std::process::exit(sample().into()) }' >> "$out/varint.rs"
rustc --edition=2024 -C overflow-checks=yes --target aarch64-apple-darwin --emit=link,llvm-ir,asm --out-dir "$out" "$out/varint.rs"
file "$out/varint"
status=0
"$out/varint" || status=$?
echo "Rust dialect via rustc: $status (expected 100)"
test "$status" = 100
