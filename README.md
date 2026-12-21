<h1 align="center">Rattle on Apple Silicon</h1>

<p align="center">
  Compile a small Rattle program to native ARM64. Edit its MIR. Run it again.
</p>

<p align="center">
  <a href="https://github.com/idejie/rattle-arm64/releases/tag/v0.2.0-alpha.1">Download</a> ·
  <a href="#quick-start">Quick start</a> ·
  <a href="#replay-the-demo">Replay the demo</a> ·
  <a href="#language-support">Language support</a> ·
  <a href="#benchmarks">Benchmarks</a> ·
  <a href="#ray-tracing">Ray tracing</a>
</p>

![The first ARM64 binary returns 63. Editing one constant in saved MIR and relinking changes the result to 77.](docs/mir-replay.gif)

This independent, experimental backend connects [Rattle’s reference frontend](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/reference) to LLVM. You can inspect every step from source to a native macOS executable, then rebuild from the saved intermediate representation (MIR) alone.

> [!IMPORTANT]
> The Mac backend supports a small unsigned integer subset. Default builds skip borrow checking, contract proofs and machine-code verification. Optional checks cover specific kernels. Use trusted inputs only.

## Quick start

### Download the Apple Silicon preview

[**Download macOS ARM64 · v0.2.0-alpha.1**](https://github.com/idejie/rattle-arm64/releases/download/v0.2.0-alpha.1/rattle-arm64-v0.2.0-alpha.1-macos-arm64.tar.gz) · [SHA256SUMS](https://github.com/idejie/rattle-arm64/releases/download/v0.2.0-alpha.1/SHA256SUMS) · [Release notes](https://github.com/idejie/rattle-arm64/releases/tag/v0.2.0-alpha.1)

Save both files in the same directory. Open Terminal in that directory and run the following commands. Continue only if the checksum passes.

```sh
shasum -a 256 -c SHA256SUMS &&
tar -xzf rattle-arm64-v0.2.0-alpha.1-macos-arm64.tar.gz &&
cd rattle-arm64-v0.2.0-alpha.1-macos-arm64 &&
./demo
```

Expect **42, 81, and 55**. The three prebuilt examples require no developer tools. To compile your own program, follow the [preview guide](release/README.md) with Python 3.10+ and Apple Clang. The binaries use ad hoc signatures and lack Apple notarization. If macOS blocks them, build from source below.

### New in v0.2.0-alpha.1

Replay Bob’s original `is_closed` from the bundled official binary MIR.
From the extracted preview directory, use native Python 3.10+ and Apple Clang.

```sh
./rattle link mac/fixtures/bob/kernel.rtm --entry is_closed -O3 -o build/mesh.dylib
python3 mac/test_rtm.py
```

The upstream MIR export runs on Linux. Linking and testing run locally on Apple Silicon.
The [Lean proofs](https://github.com/idejie/rattle-arm64/tree/v0.2.0-alpha.1/proofs)
cover the tested ARM64 sort through return or allocation trap and the mesh entry guards.
The remaining mesh caller and compiler are experimental. Proof checking runs separately.


### Build from source

Use a native terminal on an Apple Silicon Mac with Xcode Command Line Tools, Git, and Python 3.10+. The [setup script](mac/setup.sh) fetches the pinned upstream sources and installs nightly Rust and Cargo dependencies locally. You can run this example without Rosetta or a Linux machine.

```sh
git clone https://github.com/idejie/rattle-arm64.git
cd rattle-arm64
./mac/setup.sh
./mac/rattle build mac/examples/hello.rt -o build/hello
file build/hello
./build/hello
echo $?
```

Look for **`Mach-O 64-bit executable arm64`** and **`42`**. The [program](mac/examples/hello.rt) returns `6 * 7` as its exit status, so `echo $?` displays the answer.

| Inspect | What you’ll find |
| --- | --- |
| `build/hello.mir` | Function definitions from the [reference frontend](mac/Lower.antt.in) |
| `build/hello.ll` | LLVM IR and overflow checks from the [Mac backend](mac/backend.py) |
| `build/hello.s` | ARM64 instructions emitted by Apple Clang |

## Replay the demo

Start with a tiny program that returns `9 * 7`. Run these commands from the repository root after setup.

```sh
mkdir -p build
echo 'fn main() -> u8 { 9 * 7 }' > build/demo.rt
./mac/rattle lower build/demo.rt -o build/demo.mir
./mac/rattle link build/demo.mir -o build/run9
./build/run9
echo $?  # 63
```

Now change **only the saved MIR**. The following edit targets the text format of the pinned upstream revision. The original source and MIR stay intact.

```sh
sed 's/u8) 9)/u8) 11)/' build/demo.mir > build/edited.mir
./mac/rattle link build/edited.mir -o build/run11
./build/run11
echo $?  # 77
```

The [animation generator](bench/demo.py) goes one step further and deletes its temporary source before linking either binary. The [native test suite](mac/test_native.py) checks the same behavior.

## Language support

[Compile official binary MIR](docs/official-mir.md) directly through LLVM on Apple Silicon.
Choose a function from a trusted upstream crate. The same backend builds a numeric
example and [Bob's unmodified mesh check](docs/bob-rtm.md) without C++ or Rust on the Mac.

```sh
./mac/rattle link mac/fixtures/generic/metrics.rtm --entry tally -O3 -o build/tally.dylib
./mac/rattle link mac/fixtures/bob/kernel.rtm --entry is_closed -O3 -o build/mir/native3.dylib
```

Optional Z3 checks compare supported scalar MIR with the linked ARM64 instructions.
A [Lean proof](proofs/README.md) connects radix scatter, binary search and closure
in an executable algorithm model. For the mesh benchmark, Lean also decodes
linked ARM64 instructions for edge packing, reversal, duplicate detection,
binary search and all 42 sorting loops. The generated `Linked.sorted` theorem
proves equality with the radix model under a structured loop schedule and
separate buffers. [Linked.function_result](proofs/README.md#sort-function-contract)
extends the model to shared memory, stack restoration and allocation contracts.
[The ARM64 proof](proofs/README.md#from-sort-entry-to-the-caller) now spans
the linked `_sort` symbol through return to the caller, including
[all 42 physical loops](proofs/README.md#composing-all-42-loops). Under the
stated memory and runtime contracts, `Linked.sort_refinement` proves the
output array, return PC, stack pointer, preserved registers and call history
agree with the Lean model. [`Linked.sort_outcome`](proofs/README.md#allocation-failures)
also covers null allocator results through the terminal ARM64 break instruction.
For Bob's original [`is_closed` entry](proofs/README.md#mesh-entry), Lean checks
the slice ABI, stack frame, [vertex scan and edge construction](proofs/README.md#range-checks-and-edge-construction).
On a valid mesh with a successful allocation, `Linked.mesh_prefix` reaches
the sort symbol with all three directed edges per triangle in memory.
The caller and sort proofs still need to be connected. The rest of the
mesh caller and the compiler remain unverified.

The table below describes the separate text MIR profile.

| Supported today | Outside the current subset |
| --- | --- |
| `u8`, `u16`, `u32`, `u64`, `usize`, and booleans | General pointers and floating point |
| Checked arithmetic, unsigned division, remainder, and comparisons | Signed arithmetic and SIMD |
| Simple structs, tuples, field reads and writes | Slice indexing, Vec and general generics |
| Direct calls, unsigned callbacks, selected branches and loops | Threads and the standard library |

The downloadable alpha.1 preview is limited to `u8`. Build from source for wider integers and `-O3`. The entry point remains `fn main() -> u8`.

The reference frontend still assumes x86-64 data layouts. The backend handles these examples without implementing the full Darwin ABI. See the [compiler guide](mac/README.md) for details.

Run `python3 mac/test_native.py` to check the [examples](mac/examples), MIR replay, boundary values, overflow traps, and diagnostics.

## Benchmarks

[Bob mesh checker](docs/bob-mesh.md) · Compile a Rattle adaptation of the closed-mesh algorithm, inspect a Bob OBJ export on Apple Silicon and compare against the original algorithm compiled with Rust.

[Bob edge functions](docs/bob-edges.md) · On an M5 Max, optimized Rattle and Rust both averaged about 0.45 ns per call in the median run for packing and reversing an edge. The experiment checks the linked ARM64 instructions against two specifications and runs Bob’s official proof separately on Linux.

On one **Apple M5 Max**, the x86-64 builds of two functions took **1.30–1.75× as long** under Rosetta as the native ARM64 builds of the same MIR. Native `flg` timings were within 0.4% of Rust in both runs. The `mod_rm` timings varied more between runs.

![Two runs comparing native ARM64 with Rosetta for mod_rm and flg. Both native MIR builds took less time per call than the matching Rosetta builds.](docs/benchmarks/mac.svg)

[Run 1 CSV](docs/benchmarks/run-1.csv) · [Run 2 CSV](docs/benchmarks/run-2.csv) · [Benchmark driver](bench/micro.py) · [Reproduce the measurements](bench/README.md)

<details>
<summary>What do the benchmarks measure?</summary>

The C driver checks every valid input for these two upstream functions. All **64 register pairs** for `mod_rm` and **256 byte values** for `flg` matched the expected results.

Each run uses a warm-up followed by nine alternating rounds of 20 million calls. Medians include loop and call overhead. Both LLVM IR and Rust use optimization level 3 here. The quick-start CLI uses Clang at `-O0`. These tiny functions cannot predict full application performance.

The official **Linux x86-64** compiler completed bootstrap with identical stage 4 and 5 outputs. All 17 upstream example tests passed on Linux, plus separate interoperability checks for three zlib variants. Full application tests on macOS use Rust ports.

</details>

## Ray tracing

**Town at sunset** takes a separate path through the **ARM64 Rust port** of the upstream ray tracer. The experimental MIR backend cannot compile this application yet.

![The camera moves along a railway bridge toward a hilltop town at sunset and returns to its starting point.](docs/town.webp)

The camera visits 73 positions in an eight-second loop at 640 × 360. At the start, midpoint, and end of the forward pass, the uncompressed images matched the official Linux x86-64 Rattle output byte for byte.

[Rendering script](bench/town.py) · [Reproduce the animation](bench/README.md#render-the-town-animation)

## Contributing

A small reproducer is especially useful for compiler bugs. [Open an issue](https://github.com/idejie/rattle-arm64/issues/new) with the `.rt` input, the command you ran, your macOS and Clang versions, and the expected and observed behavior. For backend changes, include a regression case in [mac/test_native.py](mac/test_native.py).

## Upstream

This project uses [anthropics/rattle at 3237c149](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56). See the upstream [LICENSE](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/LICENSE) and [NOTICE](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/NOTICE) for that code.
