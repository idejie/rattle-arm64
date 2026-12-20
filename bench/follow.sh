#!/bin/bash
set -eu
cd "$(dirname "$0")"/..
while test "$(ps -p "$(cat pid)" -o args= || true)" = 'bash linux.sh'; do sleep 45; done
test -x upstream/rattle/build/rattle
taskset -c 60-71 bash bench/official.sh
echo "comparison complete"
