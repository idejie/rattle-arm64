Run three **native Apple Silicon examples** after extraction, or compile a small Rattle program with the bundled frontend and LLVM backend. This experimental preview targets ARM64 macOS.

## Try it

Download the **macOS ARM64 tar.gz** and **SHA256SUMS** from Assets into a new directory. GitHub’s automatic Source code archives omit the prebuilt tools. In that directory, run the following commands.

```sh
shasum -a 256 -c SHA256SUMS
tar -xzf rattle-arm64-v0.1.0-alpha.1-macos-arm64.tar.gz
cd rattle-arm64-v0.1.0-alpha.1-macos-arm64
./demo
```

Expect `hello` → 42, `branch` → 81, and `sum` → 55. The demo checks the exit status of each bundled binary. It requires no Python, Xcode, Rust, or network connection.

## Build a program

With ARM64 Python 3.10+ and Apple Clang from Xcode Command Line Tools, run the following from the extracted directory.

```sh
./rattle build mac/examples/hello.rt -o build/hello
./build/hello
echo $?  # 42
```

Inspect `build/hello.mir`, `build/hello.ll`, and `build/hello.s`. The included README also shows how to link saved MIR independently.

## Preview limits

- Tested locally on an Apple M5 Max running macOS 27.0.1. The binaries have ad hoc signatures and **no Apple notarization**. macOS may block downloaded binaries. In that case, use the [source build](https://github.com/idejie/rattle-arm64/tree/v0.1.0-alpha.1#quick-start).
- The backend supports small `u8` programs with checked arithmetic and selected control flow. It skips borrow checking, contract proofs, and machine-code verification. Use trusted examples only.
- Full upstream applications, including the ray tracer, remain outside this backend’s scope.
- Includes the AnTT tools and selected reference sources from [anthropics/rattle at 3237c149](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56). See the bundled notices and license files.
