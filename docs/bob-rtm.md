# Bob's is_closed from official binary MIR

The ARM64 backend reads the 5,971-byte `kernel.rtm` emitted by upstream Rattle
on x86-64 Linux. It lowers Bob's actual MIR branches, loops, storage, calls,
operands and checked arithmetic to LLVM IR. Clang assembles and links a Mach-O
library. This path has no C++ translation, C++ runtime, Rust compiler or Rosetta
dependency on the Mac. The observed imports were malloc, calloc, free and bzero.

This benchmark uses the [general binary MIR backend](official-mir.md) with [Bob 38c5000](https://github.com/Bndrwe/bob/tree/38c5000dbf6ed1eefd38a730b6f7eb4f13010538/kernel)
and [Rattle 3237c149](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle).
The checked-in [MIR fixture](../mac/fixtures/bob/kernel.rtm) is distributed with
[Bob's license](../mac/fixtures/bob/LICENSE). The compiler selects functions by name and follows their item IDs.
No benchmark names or artifact hashes are required by the backend. Changes to the
source need a fresh upstream export. The production frontend still runs on Linux.

## Replay on Apple Silicon

With Python 3.10+ and Xcode command line tools, from this checkout run

```sh
./mac/rattle link mac/fixtures/bob/kernel.rtm --entry is_closed -O3 -o build/mir/native3.dylib
file build/mir/native3.dylib
otool -L build/mir/native3.dylib
nm -u build/mir/native3.dylib
python3 mac/test_rtm.py
```

This needs no Bob checkout. To additionally check a local Bob source file, use

```sh
./mac/rattle library ../bob/kernel/src/lib.rt --entry is_closed \
  --official-mir mac/fixtures/bob/kernel.rtm --port-x86-linux -O3 -o build/mir/native3.dylib
```

The second command checks the source hash before replaying the same fixture.
It will not silently translate a changed source file. Both commands write
`.ll`, `.s` and `.json` sidecars. Supply `--official-mir FILE` to the library
command to use a fresh export and its adjacent receipt. The C ABI remains

```c
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool rattle_entry(const uint32_t *corners, size_t triangle_count, uint32_t vertex_count);
```

Pass three contiguous, aligned indices per triangle. The count is in triangles.
Keep the buffer readable and unchanged during the call. The caller guarantees
the allocation is large enough. The entry traps on null with nonzero count,
size overflow or allocation failure. Vertex IDs outside the declared range return false.

## Reproduce the upstream export and check provenance

On a bootstrapped Linux x86-64 checkout of the pinned upstream revision, run these
from its `rattle/` Bazel workspace. The first script creates the packages once,
runs the official positive proof and checks two intentional contract violations.
If those packages already exist, run only the export script.

```sh
bash /path/to/rattle-arm64/bench/bob_proof.sh /path/to/bob
bash /path/to/rattle-arm64/bench/export_bob_mir.sh /path/to/output
```

The [exporter](../bench/export_bob_mir.sh) checks the pinned source, specification
and proof hashes, requests the official proof targets and runs the upstream
`rattle mir` command with the core and std interfaces. Transfer `kernel.rtm`, `kernel.rtm.json`
and `kernel.theorem` to `build/mir/` on the Mac, then run

```sh
./mac/rattle library ../bob/kernel/src/lib.rt --entry is_closed --port-x86-linux \
    --official-mir build/mir/kernel.rtm --theorem build/mir/kernel.theorem \
    -O3 -o build/mir/native3.dylib
```

The rerun used cached Bazel proof actions. Two exports matched byte for byte.
The 5,903-byte table of nine packed functions occurs exactly once in the pinned
theorem at offset 2,043,389. The benchmark checks the pinned theorem digest. The CLI checks the
function table and records the supplied theorem digest. A different toolchain or theorem serialization
requires review. The manifest records whether the source and theorem were checked.
It always records `verified: false`. A shared MIR table establishes provenance
and does not transfer the x86-64 verdict to ARM64.

## Lowering and runtime

The [decoder](../mac/rtm.py) follows upstream's packed MIR representation.
The [emitter](../mac/rtm_llvm.py) walks dependencies starting at is_closed.
It emits the six reachable functions including in_range, edges, pack, flip and
contains. The remaining GLB functions are indexed without decoding their bodies.
The [LLVM runtime](../mac/rtm_runtime.ll) supplies private representations and
specialized implementations of slice iteration, vector operations, binary search
and radix sort. The compiler counts three pushes in the iterator body and reserves that many slots per row.
It does not compile arbitrary generic std or core MIR.

Two stable passes handle packed keys with a small varying-bit range. Other inputs
use six 11-bit passes. Both paths allocate one extra key array and a bounded
histogram. The memory footprint has not been benchmarked.

## Checks and remaining proof obligations

The [ARM64 checker](../bench/rtm_arm_check.py) uses the actual optimized entry's
disassembly. It fails closed on unreviewed text or code layout. With the Z3 environment
from [the edge experiment](bob-edges.md), run

```sh
build/smt/bin/python bench/rtm_arm_check.py build/mir/native3.dylib
build/smt/bin/python bench/bob_native_proof.py
```

The 21 instruction queries include 20 local transition checks and one wrong-rotation
control. They cover input guards, vertex range checks, edge stores, adjacent duplicates,
reverse lookup and return values. The separate mathematical queries cover offsets,
scatter bounds, stable radix ordering and binary search. These checks trust otool,
the handwritten instruction model, loop cut points, the ABI and memory assumptions.
They assume an ordered permutation at the machine-level sort call. They do not verify
the entire sort machine code, allocator, compiler transformation, or a composed
proof across every loop and execution path. There is no end-to-end machine-code verdict.

## Measurements

The comparison uses the [same OBJ fixtures](bob-mesh.md) and two optimization levels.
With the old library available, include it via `--previous`. Omit that option on
a fresh checkout. Only the benchmark builds the older C++ adapter and Rust reference.

```sh
source mac/env.sh
export RUSTUP_TOOLCHAIN=nightly-2026-08-15
python3 bench/bob_native.py --theorem build/mir/kernel.theorem \
    --previous build/generic/baseline.dylib build/mesh/part.obj build/mesh/gear.obj
```

All versions agreed on 6,115 meshes. The standalone test also compares 1,500
seeded meshes per optimization level with a direct Python reading of the closure
predicate, checks 50 sorting cases and rejects modified artifacts.

Apple M5 Max, median milliseconds over nine rotating rounds after warmup.
Each mesh has 10,000 triangles in shuffled tetrahedra. Timing includes the foreign call,
allocation, sorting and validation. Input preparation and compilation are excluded.

| Vertex IDs | General MIR backend | Previous MIR backend (b306e34) | Rust |
| --- | ---: | ---: | ---: |
| Dense | 0.306 | 0.297 | 0.427 |
| Dense near u32 limit | 0.315 | 0.308 | 0.419 |
| Spaced by 400,003 | 0.474 | 0.472 | 0.411 |

[Raw samples](benchmarks/generic-mir.json) use native3 for the general backend,
previous for the prior fixed backend, arm3 for the callback adapter and rust for
the reference. The optimized ARM64 text matched the prior backend byte for byte.
The medians vary across runs. Sparse IDs remain slower than Rust. The earlier
[C++ comparison](benchmarks/bob-rtm.json) used a different baseline.
