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

The [Lean model](../proofs/README.md) proves the closure decision equivalent to
the mesh predicate for arbitrary lists of u32 triangles. It derives sortedness
and permutation from the counting and scatter algorithms. Under the native
length guard, the combined theorem also bounds the modeled sort accesses.
Use `--check-composition` in place of `--check-arm` below to include Lean 4.19.0,
the dependency audit and comparisons with the actual ARM64 library.

Use the Z3 environment from [the edge experiment](bob-edges.md). With the
upstream theorem and sample meshes in place, the following command builds the
optimized library, checks it and then inspects the meshes.

```sh
build/smt/bin/python bench/bob_native.py --check-arm --theorem build/mir/kernel.theorem \
    --inspect build/mesh/part.obj build/mesh/gear.obj
```

The check runs before any benchmark calls. It exits with an error if a proof
query is inconclusive, a negative control fails to produce a counterexample,
or control flow falls outside the supported shape. The [path extractor](../bench/arm_cfg.py)
locates symbols and follows branch targets, fall-through, padding and direct jumps.
It checks the binary digest against the current build manifest. No previous text
digest or instruction address is required. The checkers still expect specific
register roles, instruction sequences, loop schedules and branch structure.
A different compiler or optimization level may require additional proof rules.

| Checker | Positive checks | Negative controls |
| --- | ---: | ---: |
| [Closure transitions](../bench/rtm_arm_check.py) | 20 | 1 |
| [Sort loop bodies](../bench/rtm_sort_check.py) | 42 | 4 |
| [Bulk and tail dispatch](../bench/rtm_sort_check.py) | 16 | 1 |
| [Sort control and allocation arguments](../bench/rtm_sort_check.py) | 1 | 1 |
| [Arithmetic and invariants](../bench/bob_native_proof.py) | 34 | 4 |

The closure checker covers guards, range checks, edge stores, adjacent duplicates,
reverse lookup and return values. The sort checker reads the linked disassembly
and checks two mask reduction loops and five loops per radix pass. Six sparse
passes and two dense passes each have a bulk count, a tail count, an exclusive
prefix scan, a bulk scatter and a tail scatter.

For the NEON reduction the checker models eight input keys and arbitrary prior
accumulators. For the radix bodies it compares the reads and writes in each
buffer with a scalar pass, including repeated writes to the same bucket.
It also checks pointer advances and back edges. Negative controls change the
lane rotation, digit mask, prefix stride and scatter increment.

The mathematical checks address count partitions, prefix sums, cursor updates,
slot coverage, disjoint intervals, stable order, group bounds, key ordering and
binary search. They assume consistent frequencies and an initial histogram.
The transition checks assume live registers at each loop entry, disjoint buffers,
valid storage and the reviewed Darwin ABI. They trust otool, Z3 and the handwritten
models. The closure checker still assumes an ordered permutation at the sort call.
The schedule checker reconstructs reciprocal multiplication from the linked
instructions and proves quotient bounds and remainder dispatch for group sizes
3, 5 and 6. The control checker checks the mask decision, allocation arguments,
zeroing calls, scan setup and cleanup using summarized loop exits. Negative
controls include an incorrect reciprocal and an undersized histogram.

With `--check-composition`, [the certificate generator](../bench/linked_lean.py)
also exports selected linked words to Lean. The resulting `Linked.checked`
theorem connects their restricted execution semantics to the closure predicate.
See the [scope and replay instructions](../proofs/README.md#linked-instructions).
The generated `Linked.sorted` theorem covers the structured execution of all
42 sorting loops, including NEON and scalar mask reduction, bulk and tail
histogram counts, prefix scans and stable scatter. It proves equality with
the Lean radix model for bounded lists of unsigned 64-bit keys. The Z3 queries
remain separate. The [function contract](../proofs/README.md#sort-function-contract)
adds a common word heap, scheduling arithmetic, register setup, stack
restoration and a runtime call protocol. The [small-step interpreter](../proofs/README.md#from-physical-instructions-to-basic-blocks)
executes physical words. [The composed proof](../proofs/README.md#composing-all-42-loops)
covers the two mask loops, 16 histogram counts, eight prefix scans and 16
stable scatters. Starting at the initialized mask entry, it derives the
schedule, follows allocation and reset calls under their contracts, and
returns the model output in the source buffer at the final scatter exit.
[The entry-to-caller proof](../proofs/README.md#from-sort-entry-to-the-caller)
connects that trace to the physical prologue, saved frame, both frees and
the caller. `Linked.machine_result` gives the exact modeled step count and
the result in the original array. `Linked.sort_refinement` proves agreement
with `executeSort` on the normal path, including the ownership protocol.
These theorems require valid entry registers and memory, successful fresh
allocations for nontrivial inputs, and the modeled runtime contracts. The
[unified outcome theorem](../proofs/README.md#allocation-failures) also
handles null allocation results. A failed calloc traps with the temporary
buffer still allocated. The [mesh entry proof](../proofs/README.md#mesh-entry)
covers the original slice arguments and guards. The [mesh prefix proof](../proofs/README.md#range-checks-and-edge-construction)
extends through the vertex scan and edge allocation to the sort call.
It establishes the complete input array at the call boundary. Applying
the sort theorem there and verifying the subsequent caller remain open.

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
predicate, checks 630 sorting cases and rejects modified artifacts.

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

The [repeat with --check-arm](benchmarks/checked-sort.json) used the same baseline
and excluded verification time from the runtime measurements. Median native times
were 0.294, 0.319 and 0.483 ms respectively. The linked text still matched the
previous backend. The nine-run samples describe this machine and workload only.

The [run with the Lean model](benchmarks/composed-model.json) passed all 6,115
mesh comparisons. Native medians were 0.302, 0.296 and 0.477 ms. Rust medians
were 0.408, 0.410 and 0.405 ms. The slower sparse case remains visible in the
results. The model and its proof checks run outside the timing loop.

The [linked refinement run](benchmarks/linked-refinement.json) repeated the
6,115 comparisons with `--check-composition`. The raw text section matched the
previous library byte for byte. Checking happens before timing. The medians
below are milliseconds for 10,000 triangles across nine rounds.

| Vertex IDs | Native ARM64 | Previous library | Rust |
| --- | ---: | ---: | ---: |
| Dense | 0.307 | 0.304 | 0.417 |
| Dense near u32 limit | 0.298 | 0.306 | 0.423 |
| Spaced by 400,003 | 0.466 | 0.461 | 0.403 |

The sparse workload took about 16% longer than Rust. Differences between the
two libraries with identical instructions illustrate run-to-run variation.

### Sorting loop refinement

The [sorting refinement run](benchmarks/sort-refinement.json) included the
generated `Linked.sorted` and `Linked.checked` certificates. All 6,115 meshes
agreed. The linked text again matched the previous library byte for byte.
Values below are median milliseconds over nine rounds of 10,000 triangles.
The timings exclude the offline certificate checks.

| Vertex IDs | Native ARM64 | Previous library | Rust | Native time relative to Rust |
| --- | ---: | ---: | ---: | ---: |
| Dense | 0.3051 | 0.3043 | 0.4101 | 25.6% less |
| Dense near u32 limit | 0.3033 | 0.3060 | 0.4095 | 25.9% less |
| Spaced by 400,003 | 0.4757 | 0.4767 | 0.4038 | 17.8% more |

The independent [sort regression](../mac/test_rtm.py) calls an LLVM wrapper
around the sort helper. Its 630 cases cover every length from 0 through 120
and five larger sizes, each with five key masks. The small sizes exercise a
full joint period of the 3, 5, 6 and 8-key group widths. The wrapper checks
outputs against Python sorting. The certificate uses the original linked
library without this wrapper.

### Sort function contract

The [function contract run](benchmarks/sort-function.json) passed 6,115 mesh
comparisons. The linked text matched the previous library byte for byte.
These medians are milliseconds for 10,000 triangles over nine rounds. The
offline Lean and Z3 checks are excluded.

| Vertex IDs | Native ARM64 | Previous library | Rust |
| --- | ---: | ---: | ---: |
| Dense | 0.3065 | 0.3069 | 0.4290 |
| Dense near u32 limit | 0.3081 | 0.3095 | 0.4113 |
| Spaced by 400,003 | 0.4795 | 0.4796 | 0.4096 |

A separate assembly caller checked SP, x19 through x29, output and guard
words in 630 cases. With each allocator forced to return null, both dense
and sparse calls trapped. Zero- and one-element inputs bypassed allocation.
These tests exercise reassembled code with a test harness. The generated
Lean certificate uses the unmodified library.

### Physical instruction checks

The [small-step run](benchmarks/small-step.json) repeats the comparison on
the same binaries after both certificate jobs exited. The earlier run
overlapped the relocation checks and showed more timing variation. All
6,115 mesh comparisons passed. The native text matched the previous text
byte for byte. The new proofs run offline. Values are median milliseconds
over nine rounds for 10,000 triangles.

| Vertex IDs | Native ARM64 | Previous library | Rust |
| --- | ---: | ---: | ---: |
| Dense | 0.3081 | 0.3085 | 0.4320 |
| Dense near u32 limit | 0.3052 | 0.3080 | 0.4282 |
| Spaced by 400,003 | 0.4786 | 0.4798 | 0.4045 |

### Physical count loops and dynamic budgets

The [count regression](benchmarks/count-budget.json) ran after the offline
proof jobs completed. The current and previous native text sections matched
byte for byte. All 6,115 mesh comparisons passed. The table shows median
milliseconds over nine rounds of 10,000 triangles. Differences between the
two native columns reflect timing variability.

| Vertex IDs | Native ARM64 | Previous library | Rust |
| --- | ---: | ---: | ---: |
| Dense | 0.2933 | 0.3008 | 0.4037 |
| Dense near u32 limit | 0.2970 | 0.3048 | 0.4073 |
| Spaced by 400,003 | 0.4562 | 0.4588 | 0.4021 |

The normal and padded images both passed the 16 count certificates. Each
replay rejected 16 individually shifted count back edges. The 12,001-key
example exhausted the historical limit and passed with the new budget.
Separate interpreter probes passed at 65,536 and 65,537 keys with one
nonzero key equal to the length minus one. These two cases exercise the
dense bin limit and the switch to sparse sorting.

### Physical stable scatter loops

Both the original and padded layouts passed the Lean certificates for all
16 scatter loops. Each layout passed 32 order-sensitive replays and rejected
48 altered output stores and 16 shifted back edges. The native regression
passed 6,115 mesh comparisons. The optimized Mach-O text section matched
the previous build byte for byte. Certificate checking runs offline.

The [scatter regression](benchmarks/stable-scatter.json) records nine rounds
on 10,000 triangles. Times are medians in milliseconds. Small differences
between identical native builds illustrate timing noise.

| Vertex IDs | Native O3 | Previous | Rust |
| --- | ---: | ---: | ---: |
| Dense | 0.3069 | 0.3113 | 0.4641 |
| Dense near u32 limit | 0.3130 | 0.3128 | 0.4489 |
| Spaced by 400,003 | 0.4870 | 0.4918 | 0.4554 |

### All 42 physical loops

Both the original and relocated images passed the composed Lean theorem
from initialized mask entry through final scatter. Each image passed 31
mask replays, 96 single passes, 72 pass pairs and 24 complete schedules.
The native regression passed 6,115 mesh comparisons. The O3 text section
matched the previous library byte for byte. The additional certificate
checks run offline.

The [raw samples](benchmarks/physical-loops.json) measure the complete
mesh predicate on 10,000 triangles after the proof jobs finished. Each cell
is the median of nine timed calls in milliseconds, excluding warmup.

| Vertex IDs | Native O3 | Previous | Rust |
| --- | ---: | ---: | ---: |
| Dense | 0.3027 | 0.3041 | 0.4203 |
| Dense near u32 limit | 0.3055 | 0.3086 | 0.4088 |
| Spaced by 400,003 | 0.4736 | 0.4747 | 0.4140 |

The native implementation took less time on both dense fixtures. Rust
took less time on the sparse fixture. Small timing differences between
the identical native builds are consistent with measurement noise.

### Entry-to-caller refinement

The original and relocated Mach-O images both passed the Lean audit of
`Linked.machine_result` and `Linked.sort_refinement`. Each image passed
22 exact-cost function replays and rejected nine boundary mutations.
The native ABI harness passed 630 checks and exercised null results from
both allocators. The mesh harness passed 6,115 comparisons.

The [timing samples](benchmarks/sort-entry-return.json) cover the complete
10,000-triangle predicate after the proof jobs finished. Values are median
milliseconds over nine timed calls after warmup.

| Vertex IDs | Native O3 | Previous | Rust |
| --- | ---: | ---: | ---: |
| Dense | 0.3111 | 0.3093 | 0.4212 |
| Dense near u32 limit | 0.3113 | 0.3094 | 0.4218 |
| Spaced by 400,003 | 0.4741 | 0.4755 | 0.4258 |

Proof construction and checking run offline. The O3 text section matched
the previous build byte for byte. The two dense fixtures favored native
O3 and the sparse fixture favored Rust.

### Allocation outcomes and mesh entry

Both the original and relocated images passed the Lean dependency audit,
24 allocator replays, 12 slice replays and 19 model comparisons per image.
The native ABI probe checked 630 sort cases, both allocator faults on both
schedules, empty input, two slice alignments and both invalid slice guards.

The [raw samples](benchmarks/sort-outcome.json) measure the full predicate
on 10,000 triangles after proof checking finished. Each value is the median
of nine samples in milliseconds. All 6,115 mesh comparisons passed.

| Vertex IDs | Native O3 | Previous | Rust |
| --- | ---: | ---: | ---: |
| Dense | 0.3038 | 0.3050 | 0.4225 |
| Dense near u32 limit | 0.3066 | 0.3075 | 0.4177 |
| Spaced by 400,003 | 0.4787 | 0.4754 | 0.4035 |

Native O3 and the previous build had identical text sections. The small
timing differences between those builds reflect run variation. Sparse IDs
remain the slowest case relative to Rust.

### Vertex scan and edge construction

The [prefix proof](../proofs/README.md#range-checks-and-edge-construction)
passed on both the original and relocated images, together with 52 prefix
replays, 61 rejected instruction mutations and 19 model comparisons per
image. The 630 native sort ABI checks and all 6,115 mesh comparisons passed.
Injecting a failed edge allocation produced SIGTRAP on valid and empty
inputs. Out-of-range vertices in each of six positions bypassed allocation.

The [raw samples](benchmarks/mesh-prefix.json) cover 10,000 triangles after
both certificate jobs finished. Values are median milliseconds over nine
samples of the complete predicate. Native O3 has the same machine code
as the previous build. Proof checking runs offline.

| Vertex IDs | Native O3 | Previous | Rust |
| --- | ---: | ---: | ---: |
| Dense | 0.3120 | 0.3048 | 0.4166 |
| Dense near u32 limit | 0.3087 | 0.3081 | 0.4306 |
| Spaced by 400,003 | 0.4808 | 0.4766 | 0.4251 |

Rust remains faster for the sparse fixture. These measurements cover the
three fixtures above and do not predict performance on arbitrary meshes.
