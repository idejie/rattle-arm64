#!/usr/bin/env bash
# Run in a fresh, bootstrapped Linux Rattle workspace. Preserve both packages for inspection.
set -euo pipefail
bob=${1:?Pass the path to a Bob checkout}
rev=38c5000dbf6ed1eefd38a730b6f7eb4f13010538
[[ $(git rev-parse HEAD) == 3237c1496bb7566637d2bacf51c67d8c984d4e56 && -f bazel/rules.bzl ]]
pkg=bob_38c5000
bad=${pkg}_negative
mkdir "$pkg" "$bad"
git -C "$bob" archive "$rev" kernel src proofs BUILD.bazel | tar xf - -C "$pkg"
sed -i 's|@rattle//|//|g;s|//kernel|//bob_38c5000/kernel|g;/^load(.*strip.bzl/d;/^stripped_binary(/,/^)/d' \
    "$pkg/BUILD.bazel" "$pkg/kernel/BUILD.bazel"
bazel build "//$pkg/kernel:kernel" "//$pkg:bob_proved"
"bazel-bin/$pkg/bob_proved" version
cp -R "$pkg/kernel" "$bad/"
sed -i 's/(a as u64) \* 4294967296 + (b as u64)/(b as u64) * 4294967296 + (a as u64)/' "$bad/kernel/src/lib.rt"
if bazel build "//$bad/kernel:kernel" >"$bad/check.log" 2>&1; then
    echo "Incorrect pack passed the proof" >&2
    exit 1
fi
grep -F 'error: `pack` has goals' "$bad/check.log"
grep -F 'goal returns' "$bad/check.log" | grep -F 'specs.pack a b'
