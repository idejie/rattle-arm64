#!/bin/bash
set -euo pipefail
source "$(dirname "$0")/remote.sh"
cd "$(dirname "$0")"/..
mkdir -p build/official
ssh -o BatchMode=yes -o ConnectTimeout=15 "$RATTLE_SSH_HOST" "cd $RATTLE_REMOTE_DIR && tar czf - linux.log official.log rust2.log v3.log lean.log fetch.log results/*.json results/*.elf results/*.ppm" | tar xzf - -C build/official
cp build/official/results/* build/official/
