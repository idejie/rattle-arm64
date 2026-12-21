# Historical slice translation benchmark

This page describes commit 5ae3e4e. The current [official binary MIR path](bob-rtm.md)
replaces this translation for is_closed. Use the current instructions for new builds.

The source build of `mac/rattle` accepts the unedited
[Bob kernel at 38c5000](https://github.com/Bndrwe/bob/blob/38c5000dbf6ed1eefd38a730b6f7eb4f13010538/kernel/src/lib.rt).
The library command compiles the public entry and its five dependencies from that file.
Bob's separate GLB routines are outside this call graph. The full CAD application
still needs additional compiler support.

## Build and inspect

Run on an ARM64 Mac with Xcode command line tools, Python 3.10+ and Bob at the revision above.

```sh
./mac/setup.sh
./mac/rattle library ../bob/kernel/src/lib.rt --entry is_closed \
    --port-x86-linux -O3 -o build/p0/native3.dylib
file build/p0/native3.dylib
nm -gU build/p0/native3.dylib | grep rattle_entry
```

The flag explicitly opts into compiling a crate marked `#![targets("x86_64-linux")]` for a different platform.
It is specific to the library profile. The source file remains untouched. The compiler validates
a byte-identical snapshot with upstream AnTT file and body grammars and uses a separate
[typed subset frontend](../mac/slices.py) to generate C++17, LLVM IR and a Mach-O library.
It emits the C++ translation, LLVM IR and a JSON manifest beside the library. The manifest
records the source hash, normalized contract tokens, reachable functions and binary hash.
This path bypasses the reference MIR frontend and does not invoke rustc. The existing
`build`, `lower` and `link` commands retain their reference MIR behavior.

The exported function has the following C interface.

```c
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool rattle_entry(const uint32_t *corners, size_t triangle_count, uint32_t vertex_count);
```

Supply three contiguous, aligned 32-bit indices per triangle. The count is measured in
triangles. A null pointer is permitted only for zero triangles. The caller must keep the
buffer readable and unchanged during the call. The entry checks size arithmetic but cannot
verify the actual allocation behind a foreign pointer. Invalid indices into a slice or array
trap. A vertex ID outside the supplied vertex count returns false under Bob's logic.
Allocation failure may terminate the process.

For a direct check with Bob's CLI installed, run

```sh
mkdir -p build/mesh
echo 'p = box(4,2,0.4) | cut(cyl(0.5,0.6,segs=64))' | bob eval --json --out build/mesh/part.obj -
bob eval --json --out build/mesh/gear.obj ../bob/examples/gear_train.pipe
python3 bench/bob_native.py --inspect build/mesh/part.obj build/mesh/gear.obj
```

The [runner](../bench/bob_native.py) checks the pinned source, spec and proof file hashes,
rebuilds the ARM64 library and calls it on the [same OBJ fixtures](bob-mesh.md).
Inspection needs no Rust reference or adapted mesh implementation.

## Supported subset

The [small runtime](../mac/slice_core.hpp) provides checked unsigned arithmetic, scalar reads
through shared references, typed local fixed arrays, borrowed rows, contiguous slices,
iteration, checked indexing, vector construction and push, sorting, length and a restricted
binary search result match. The [array example](../mac/examples/slices.rt) exercises dynamic
row and column indices. Compile it with `--entry pick` and no port flag.

The subset expects trusted, well-typed input. It lacks a borrow checker, general type
inference, mutable references, arbitrary generics, user-defined traits and the full Rattle
standard library. Standalone untyped index literals default to usize. The library ABI
accepts a read-only slice followed by unsigned scalars and returns a scalar. References
cannot escape via the result. The default compiler profile remains available for scalar,
record and function-pointer examples.

## Validation and performance

```sh
python3 mac/test_native.py
python3 mac/test_slices.py
clang++ -std=c++17 -O2 -fsanitize=address,undefined -fno-sanitize-recover=all \
    mac/test_slice_core.cpp -o build/p0/core
build/p0/core
source mac/env.sh
export RUSTUP_TOOLCHAIN=nightly-2026-08-15
python3 bench/bob_native.py build/mesh/part.obj build/mesh/gear.obj
```

The comparison checks both optimization levels of both Mac paths against Rust built from
the same kernel after removing Rattle annotations. All five versions agreed on 6,115 inputs
including the two OBJ fixtures, damaged meshes and large buffers. The standalone runtime
test compares both sorting paths against std::sort and checks search results on duplicates.

Apple M5 Max, 10,000 triangles in shuffled tetrahedra, median milliseconds over nine rounds
with rotating order after warmup. Timings include the Python-to-native call, allocation,
sorting and validation. Compilation and input preparation are excluded.

| Vertex IDs | Original source -O3 | Earlier adapter -O3 | Rust -O3 |
| --- | ---: | ---: | ---: |
| Consecutive from zero | 0.333 | 0.557 | 0.433 |
| Consecutive near the u32 limit | 0.331 | 0.511 | 0.426 |
| Spaced by 400,003 | 0.577 | 0.531 | 0.428 |

[Raw samples in milliseconds](benchmarks/bob-native.json) use native3 for this library
and arm3 for the earlier adapter. Dense keys can use two stable counting passes after
masking constant bits. Scratch storage includes one extra key array and a bounded histogram.
Sparse keys fall back to std::sort. The Rust reference uses its own sorting implementation.
This comparison measures the entire combination of compiler and runtime on these meshes.

## Proof boundary

[Official Linux reproduction](../bench/bob_proof.sh) builds the unedited kernel and
`bob_proved` with upstream 3237c149. The successful Bazel rerun reused cached work.
In an isolated copy, changing the out-of-range branch to return true failed the
`returns-then-not-in_range` obligation at line 80. The [pinned hashes](../bench/bob_kernel.sha256) are taken from those Linux inputs.
A hash match identifies the same files and does not certify a new binary.

Run `build/smt/bin/python bench/bob_native_proof.py` with the Z3 setup in
[the edge experiment](bob-edges.md). It checks arithmetic lemmas for row addressing,
capacity, histogram scatter, digit ordering, reverse edges and binary search. Negative
controls drop the column bound, allow only input-size checks or remove stable tie ordering.
The proof assumes valid storage, a correct histogram and the stated sorting/search invariants.

The Mac library does not consume the x86 verdict. Its manifest records `verified: false`.
The independent models do not establish compiler correctness, memory safety of the C++
implementation or end-to-end verification of the emitted ARM64 instructions.
