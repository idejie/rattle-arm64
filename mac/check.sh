#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
export ANTT_CACHE_DIR="$PWD/.mac-tools/cache"
mkdir -p "$ANTT_CACHE_DIR"
upstream/antt/target/debug/antt check upstream/antt/docs/primer/src/Toy.antt
upstream/antt/target/debug/antt check upstream/rattle/reference/src > .mac-tools/reference.log 2>&1 || { tail -30 .mac-tools/reference.log; exit 1; }
tail -1 .mac-tools/reference.log
python3 mac/parse.py upstream/rattle/tests/dialect/varint/src/main.rt
python3 mac/parse.py upstream/rattle/tests/programs/bare/src/main.rt
bad=$(mktemp)
trap 'rm -f "$bad"' EXIT
echo 'fn ( -> {' > "$bad"
status=0
python3 mac/parse.py "$bad" || status=$?
test "$status" = 2
echo 'fn main() -> u8 { let = ; }' > "$bad"
status=0
python3 mac/parse.py "$bad" || status=$?
test "$status" = 2
./mac/demo.sh
