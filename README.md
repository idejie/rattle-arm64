# Rattle on Apple Silicon

Compile small [Rattle](https://github.com/anthropics/rattle) programs into native ARM64 executables on macOS. This independent experiment connects the upstream reference frontend to a small LLVM backend. You can inspect the intermediate representation (MIR), edit it, and rebuild the executable without the original source.

**Status: experimental.** The Mac backend supports a small scalar subset of Rattle. It skips borrow checking, contract proofs, and machine-code verification. Use trusted examples only. The full application benchmarks on macOS use separate Rust ports.

![MIR replay on Apple Silicon. Compile 9 × 7, remove the source, then change 9 to 11 in saved MIR. The native exit status changes from 63 to 77.](docs/mir-replay.gif)

**One edit, two native runs.** The [animation generator](bench/demo.py) deletes the temporary source after lowering, checks both binaries with `lipo`, and runs them before drawing this walkthrough. Changing one MIR constant takes the exit status from **63** to **77**.

## What the native backend demonstrates

| Capability | How we checked it | Observed result |
| --- | --- | --- |
| Native execution | Inspect each test binary with `lipo`, then run it locally | ARM64 executables returned 42, 81, and 55 for arithmetic, branching, and a loop |
| Independent MIR replay | Delete the source, link saved MIR, then change only the multiplier in MIR from 9 to 11 | The result changed from 63 to 77 |
| Exhaustive checks for two upstream functions | Compare each implementation against expected values in a shared C driver | `mod_rm` passed 64/64 valid register pairs and `flg` passed 256/256 byte inputs |
| Failure handling | Compile invalid syntax, a type mismatch, and unsupported division, then run an overflow case | All three invalid or unsupported programs were rejected. Checked overflow triggered `SIGTRAP` |

See the [native tests](mac/test_native.py) and [benchmark driver](bench/micro.py) for the checks behind each result. Exhaustive coverage applies only to the input domains of these two functions.

### Native performance on Apple Silicon

![Two runs on an Apple M5 Max. For both functions, native ARM64 MIR code took less time than its Rosetta build. Native flg timings were within 0.4% of Rust.](docs/benchmarks/mac.svg)

Across two runs, the x86-64 builds of the same MIR took **1.30–1.75× as long** under Rosetta as the native ARM64 builds. Native `flg` medians were within 0.4% of Rust in both runs. Native `mod_rm` varied from 0.506 to 0.673 ns per call, so its advantage over Rust was less consistent.

The benchmark compiles the emitted LLVM IR and Rust code at optimization level 3 and alternates execution order after warm-up. The quick-start CLI uses Clang at `-O0`. These short functions include loop and call overhead and cannot predict whole-application speed.

[Raw samples, run 1](docs/benchmarks/run-1.csv) · [Raw samples, run 2](docs/benchmarks/run-2.csv) · [Chart generator](bench/chart.py) · [Reproduction steps](bench/README.md)

## Quick start

Use a native Apple Silicon terminal with Xcode Command Line Tools, Git, and Python 3.10 or later. Clone the repository and run the setup script from its root. The first setup downloads the upstream checkout, nightly Rust, and Cargo dependencies. The native compiler example runs locally without Rosetta or a Linux host.

```sh
git clone https://github.com/idejie/rattle-arm64.git
cd rattle-arm64
./mac/setup.sh
./mac/rattle build mac/examples/hello.rt -o build/hello
file build/hello
./build/hello
echo $?
```

Expect `Mach-O 64-bit executable arm64` and an exit status of **42**. The [example](mac/examples/hello.rt) returns its result as the process exit status, so it prints nothing.

```rust
#[total]
fn main() -> u8
    ensures { result ≡ 42 }
{
    6 * 7
}
```

The multiplication computes the result. The Mac backend leaves the `ensures` clause unchecked.

## Follow the compilation

```text
hello.rt   →   hello.mir   →   hello.ll   →   hello.s   →   hello
  source       Rattle MIR      LLVM IR        assembly      ARM64 Mach-O
```

1. [Lower.antt.in](mac/Lower.antt.in) invokes the upstream Rattle reference frontend through AnTT. It saves the entry point and function definitions in a revision-specific text format.
2. [backend.py](mac/backend.py) translates supported MIR operations into LLVM IR, including traps for arithmetic overflow.
3. [mac/rattle](mac/rattle) invokes Apple Clang to emit ARM64 assembly and link the executable. This path never translates the input program into Rust.

### Replay MIR independently

The [loop example](mac/examples/sum.rt) adds the integers from 1 through 10. Run the two compiler stages separately to see exactly what crosses the frontend boundary.

```sh
./mac/rattle lower mac/examples/sum.rt -o build/sum.mir
./mac/rattle link build/sum.mir -o build/replay
./build/replay
echo $?  # 55
```

The `link` step reads the saved MIR alone. Run `python3 mac/test_native.py` to test source deletion, direct MIR edits, branches, loops, boundary values, overflow traps, and rejected inputs.

## What works today

| Area | Mac ARM64 backend |
| --- | --- |
| Values | `u8` parameters and returns, constants, and locals |
| Arithmetic | Checked addition, subtraction, multiplication, and integer comparisons |
| Control flow | Direct function calls, selected branches and loops |
| Native output | LLVM IR, ARM64 assembly, and Mach-O executables |
| Outside the current subset | Division, aggregate types, pointers, floating point, SIMD, threads, and the standard library |

The reference frontend still uses x86-64 layout assumptions. A general Darwin ABI and the upstream verification pipeline remain open work. See the [Mac compiler guide](mac/README.md) for implementation details and limitations.

## How to read the benchmarks

The [benchmark suite](bench/README.md) separates three execution paths. The recorded results below use upstream [revision 3237c149](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56).

| Execution path | What the experiment established |
| --- | --- |
| Experimental MIR backend on Apple Silicon | Two upstream functions matched their Rust counterparts across all 64 input pairs for `mod_rm` and all 256 inputs for `flg`. |
| Official Rattle compiler on x86-64 Linux | Bootstrap stages 4 and 5 produced identical bytes. All 17 upstream example tests passed. Three zlib variants also passed separate interoperability checks. |
| Rust ports on Apple Silicon and Rosetta | Both builds reproduced the official Linux Rattle images byte for byte on five identical serialized scenes at 160 × 90. |

The full examples cover expression compilation, chunking, rounding, compression, and ray tracing. Their Mac results measure the Rust ports. Running these applications directly through the Mac MIR backend remains a project goal.

### Ray tracing on Apple Silicon

![A moving camera follows the railway bridge toward a hilltop town at sunset, then returns to the original viewpoint.](docs/town.webp)

**Town at sunset** · 640 × 360 · 73 camera views · 8-second loop

The ARM64 **Rust port** of the upstream ray tracer rendered each view with a moving camera. The first, middle, and last views of the forward pass matched official x86-64 Rattle output byte for byte before animation encoding. This demo illustrates application portability. The experimental Mac MIR backend currently supports scalar programs only.

[Camera and rendering script](bench/town.py) · [Reproduce the animation](bench/README.md#render-the-town-animation)

## Explore the project

- [Mac examples](mac/examples) — arithmetic, branching, and loops.
- [Native regression tests](mac/test_native.py) — executable checks for the supported subset.
- [Benchmark guide](bench/README.md) — inputs, compiler flags, timing methods, and optional Linux setup.

The setup script downloads upstream sources into the ignored `upstream/` directory. See the upstream [LICENSE](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/LICENSE) and [NOTICE](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/NOTICE) for that code.
