# Compiling small Rattle programs on Apple Silicon

This experimental backend supports a small subset of Rattle. Install the Xcode command line tools, Python 3.10 or later, and Git on an ARM64 Mac. Run `./mac/setup.sh` from the repository root to prepare the toolchain at upstream revision `3237c149`.

## Build and run

```sh
./mac/rattle build mac/examples/hello.rt -o build/hello
./build/hello
echo $?  # 42
file build/hello
```

The program returns a `u8` through its exit status. Use `echo $?` immediately after running it to see the result. The adjacent `.mir`, `.ll`, and `.s` files contain the reference frontend definitions, LLVM IR, and Apple Clang assembly. The `branch.rt` example makes two calls and branches, returning 81. The `sum.rt` loop adds 1 through 10 and returns 55.

## Link saved MIR independently

```sh
./mac/rattle lower mac/examples/sum.rt -o build/sum.mir
./mac/rattle link build/sum.mir -o build/replay
./build/replay
echo $?  # 55
python3 mac/test_native.py
```

The tests cover source changes, linking after deleting the source, editing MIR directly, boundary values, overflow, and invalid inputs. Overflow should trigger `SIGTRAP`. Check the compiler exit status before running the binary. A failed build leaves any earlier executable at the same path intact.

## Official binary MIR

The [binary MIR guide](../docs/official-mir.md) covers source export, proof checks and ABI limits.
Run `./mac/rattle link mac/fixtures/generic/metrics.rtm --entry tally -O3 -o build/tally.dylib`.
For the [mesh benchmark](../docs/bob-rtm.md), select `--entry is_closed` from
`mac/fixtures/bob/kernel.rtm`. Use `library SOURCE --official-mir FILE` to check the
source and MIR hashes against the export receipt.

## Other slice library entries

The older slice profile remains available for other entries.
For a small example, run `./mac/rattle slice-library mac/examples/slices.rt --entry pick -O3 -o build/pick.dylib`.
This profile uses a restricted typed translation to C++ and LLVM. The reference MIR path is described below.

## Supported features and limits

- `Lower.antt.in` passes UTF-8 source bytes to the reference frontend through `RattleReference.Program.Crates.compile_crate` and `main_id`. An empty `core` occupies the first crate slot and the application occupies the second. Programs must be independent of the standard library.
- The `.mir` file records the entry ID and the list of `Definition` values printed by AnTT `nf`. The `of_code` entries contain `RattleLanguage.Syntax.Function` values. This text format depends on the upstream revision. The `link` command reads MIR alone and never invokes rustc.
- `backend.py` emits typed LLVM stack slots and structured control flow. Functions support unsigned 8-, 16-, 32- and 64-bit integers, casts, comparisons, direct calls, and some branches and loops. Narrowing casts discard high bits. Checked addition, subtraction and multiplication trap on overflow. Division and remainder trap on zero.
- `build` and `link` accept `-O0` (default) through `-O3`. For a full-width example, see the [Bob edge benchmark](../docs/bob-edges.md).
- The backend also handles 64-bit `usize`, boolean arguments and results, early returns, non-generic single-variant structs with default representation, and tuples. LLVM records are internal values. No external struct layout is promised. Function pointers support unsigned scalar calls. Reference text MIR erases callback signatures, so indirect calls depend on trusted frontend output and matching host signatures.
- The [Bob mesh checker](../docs/bob-mesh.md) uses these features with bounds-checked native buffer callbacks.
- The reference frontend checks types and layouts using x86-64 layout assumptions. The backend lacks a general Darwin ABI, data pointers, standard library support, and concurrency. It skips the main compiler’s borrow checker, contract proofs, and machine-code verification. The examples leave `ensures` clauses unproved and unchecked at runtime. Use only trusted local inputs.

## Bootstrap and syntax checks

Run these commands from the repository root on an ARM64 Mac with the prerequisites listed above.

```sh
./mac/setup.sh
./mac/check.sh
python3 mac/parse.py upstream/rattle/tests/programs/vec/vec/src/lib.rt
```

The first build downloads upstream sources, nightly Rust, and Cargo dependencies. The setup script keeps rustup, Cargo, and test directories under `.mac-tools`. It uses the upstream `Cargo.lock` and development profile and writes binaries to `upstream/antt/target/debug`.

- `setup.sh` builds upstream AnTT and `antt-core` for stage 0 of the Rattle bootstrap.
- `parse.py` evaluates `Grammar.file` and `Grammar.body` through AnTT. It checks file declarations and top-level function bodies, skipping methods inside `impl` blocks and nested modules. Exit code 0 means acceptance, 2 means syntax rejection, and other failures indicate a tooling problem. Use small, trusted examples only.
- `demo.sh` adapts the dialect marker and entry signature of the upstream Rust-dialect varint example. It invokes rustc to emit Mach-O, LLVM IR, and assembly in `.mac-tools/demo`. The example’s `BUILD.bazel` specifies exit code 100.

`check.sh` also checks the AnTT definitions of the reference frontend. macOS lacks `/proc/self/exe`, so AnTT disables caching and repeats the checks on every run.

These bootstrap and syntax checks run locally without Rosetta, a remote host, or a Linux container. They skip Rattle type checking, borrow checking, contract proofs, MIR generation, and machine-code verification.
