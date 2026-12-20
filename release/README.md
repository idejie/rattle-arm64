# Rattle on Apple Silicon · Preview 1

An experimental LLVM backend for small Rattle programs on macOS ARM64. This independent build includes a prebuilt AnTT frontend tool and the reference definitions from [anthropics/rattle](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56). No Git, Rust, Cargo, Rosetta, or network access is needed after extraction.

## Try the binaries

Open a native Apple Silicon terminal in the extracted folder and run `./demo`. It checks three native programs with expected exit codes 42, 81, and 55. This step needs neither Python nor developer tools.

## Compile an example

Use native Python 3.10+ and Apple Clang from Xcode Command Line Tools. Run these commands from the extracted folder.

```sh
./rattle build mac/examples/hello.rt -o build/hello
file build/hello
./build/hello
echo $?  # 42
```

The output directory also contains MIR, LLVM IR, and assembly. To run the stages separately, try the loop example.

```sh
./rattle lower mac/examples/sum.rt -o build/sum.mir
./rattle link build/sum.mir -o build/replay
./build/replay
echo $?  # 55
```

Run `python3 mac/test_native.py` for regression tests. The supported subset covers u8 arithmetic, some control flow, and direct calls. Use trusted inputs only. The backend skips borrow checking, contract proofs, and machine-code verification. It cannot compile the full upstream applications.

This preview uses ad hoc signatures and has no Apple notarization. macOS may block downloaded binaries. If that happens, use the [source build](https://github.com/idejie/rattle-arm64/tree/v0.1.0-alpha.1#quick-start). Keep macOS security protections enabled.

See `upstream/LICENSE`, `upstream/NOTICE`, the notices under `upstream/antt` and `upstream/rattle`, and `cargo-licenses/` for bundled upstream components.
