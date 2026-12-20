#!/bin/bash
set -euo pipefail
source "$(dirname "$0")/remote.sh"
cd "$(dirname "$0")"/..
mkdir -p build/official
for s in "$@"; do
  case "$s" in stairs|town|room|desk|hall) ;; *) exit 2;; esac
  ssh -o BatchMode=yes -o ConnectTimeout=15 "$RATTLE_SSH_HOST" "cd $RATTLE_REMOTE_DIR/results && tar czf - $s.scene $s.json $s-rattle.ppm $s-rust.ppm" | tar xzf - -C build/official
  python3 bench/replay_mac.py "$s"
done
