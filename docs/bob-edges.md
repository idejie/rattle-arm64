# Bob edge functions on Apple Silicon

Bob encodes a directed mesh edge as two 32-bit vertex indices in a 64-bit word.
`pack(a, b)` stores the first index in the high half. `flip(edge)` exchanges the halves.
This experiment extracts both functions, including their contracts, from
[Bob 38c5000](https://github.com/Bndrwe/bob/blob/38c5000dbf6ed1eefd38a730b6f7eb4f13010538/kernel/src/lib.rt).
The Mac backend currently compiles these two functions in isolation. The full CAD application still requires additional language and library support.

## Measured call throughput

Apple M5 Max, macOS 27.0.1, Apple Clang 21, rustc 1.99 nightly.
Cells show median nanoseconds per call. Lower is faster.

| Function | Rattle -O0 | Rattle -O3 | Rust -O3 | Rattle speedup over -O0 |
| --- | ---: | ---: | ---: | ---: |
| pack | 4.245 | 0.451 | 0.448 | 9.4× |
| flip | 7.006 | 0.448 | 0.444 | 15.6× |

Both optimized implementations produced the same instructions for each function.
These results measure throughput in a loop including external calls, loop overhead and accumulation.
They establish no speed advantage over Rust or speedup for an entire CAD workload.
The baseline uses the new backend with optimization disabled.

The [shared C driver](../bench/bob_edges.c) checks all 36 ordered pairs of six boundary values and
1,000,000 deterministic pseudorandom edges, including the full 64-bit results and double reversal.
Each process then runs 20 million calls per function. The driver is compiled at -O3 and linked
separately without LTO. Rust uses the same expressions with overflow checks enabled.
One warmup precedes nine timed rounds with alternating process order. All checksums must agree.
[Raw samples and compiler versions](benchmarks/bob-edges.json)

## Reproduce on Apple Silicon

From the repository root with Python 3.10+, uv, Xcode command line tools and a Bob checkout at the revision above, run

```sh
./mac/setup.sh
source mac/env.sh
export RUSTUP_TOOLCHAIN=nightly-2026-08-15
python3 mac/test_native.py
uv venv build/smt
uv pip install --python build/smt/bin/python z3-solver==5.5.0.0
build/smt/bin/python bench/bob_edges.py ../bob
```

The [runner](../bench/bob_edges.py) pins the source and specification by SHA-256.
It builds a small Rattle entry point and checks exit status 3. For full-width calls it
exports the functions from the generated LLVM IR and replaces the process entry point
with the shared driver. Inspect `build/bob-edges/edges.mir`, `edges.ll`, `results.json`
and `otool -tvV build/bob-edges/rattle-O3`.

## What the two checks establish

**Linked ARM64 return values.** The runner reads symbol addresses and instruction words
from the optimized Rattle benchmark executable. Any unrecognized sequence stops the run.
For this build the accepted bodies are

```asm
_rt2:
    mov w8, w1
    orr x0, x8, x0, lsl #32
    ret
_rt3:
    ror x0, x0, #32
    ret
```

Z3 checks manually modeled register effects against 128-bit translations of
[Bob’s natural-number definitions](https://github.com/Bndrwe/bob/blob/38c5000dbf6ed1eefd38a730b6f7eb4f13010538/kernel/specs/Lib.antt).
Both mismatch queries are unsatisfiable over all inputs, including arbitrary high bits
in the incoming registers for 32-bit parameters. A deliberately wrong rotation by 31
admits a counterexample. The instruction model and specification transcription are trusted.
The check covers only these return values. It omits control transfer, ABI preservation,
the rest of the executable and general compiler correctness.

**Official Rattle proof on x86-64 Linux.** In a fresh bootstrapped checkout of
[upstream 3237c149](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56)
with Bazel and the standard library available, run

```sh
cd /path/to/anthropics-rattle/rattle
bash /path/to/rattle-arm64/bench/bob_proof.sh /path/to/bob
```

The [script](../bench/bob_proof.sh) creates two packages in the workspace. It adjusts
Bazel labels and removes the unrelated stripping rule. The original kernel and
`bob_proved` targets passed, including the final verdict. Swapping the parameters in the
implementation alone failed the return obligation for `a = 0`, `b = 1`.
The Linux binary reported Bob 0.1.10. Evaluating
`p = box(4,2,0.4) | cut(cyl(0.5,0.6,segs=64))` produced 196 faces, genus 1,
volume 2.886 and a watertight result.

The Mac reference frontend prints text MIR without an official proof certificate.
The Linux verdict and the local instruction check are independent. There is no
end-to-end proof linking that verdict to the ARM64 binary.
