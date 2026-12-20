# Rattle examples and Rust benchmarks

The experiments use anthropics/rattle revision `3237c149`. Start in the repository root unless a step specifies another directory. Review the upstream LICENSE, NOTICE, and third-party notices before use. Generated port sources, object files, and local research data live under `build/bench`.

## What each experiment measures

1. **Official Linux builds.** The upstream `bootstrap.sh` and Bazel build the official compiler and examples. Check each target’s verdict and test log for verification coverage. The demo launcher, exprc command parser, and test drivers have different guarantees from the core algorithms.
2. **Native MIR experiments.** `mac/rattle` uses RattleReference and the experimental LLVM backend to compile two upstream functions. The tests cover all 8 × 8 inputs for `mod_rm` and all 256 inputs for `flg`. They establish function-level behavior only. `micro.py` preserves both function bodies, removes specifications for Rust, and enables Rust overflow checks. A shared C driver calls separately compiled objects without LTO. After warm-up, nine alternating rounds of 20 million calls measure median time per call including loop overhead. For Linux x86, Mac Clang cross-compiles the LLVM object. The server builds the Rust static library and C driver.
3. **Rust ports.** `ports.py` removes specifications, proofs, models, and hierarchy annotations and adapts threading, arrays, entry points, and allocation for nightly rustc. The ports use upstream portable fallbacks for assembly and eight lanes for ray tracing. Only official x86 Rattle runs the assembly variant. The rounding port computes in `f64`, converts to `f32`, and applies upstream `mend`. The tests measure direct Rust `f32` methods separately on selected difficult inputs. Early Mac checks used `opt-level=1` for `lean_deflate`. Current scripts and Linux v3 measurements use `-O` with `-Cno-vectorize-loops` for that crate alone. Full application results on macOS measure these Rust ports.

## Reproduce the Mac experiments

```bash
./mac/setup.sh
source mac/env.sh
rustup target add x86_64-apple-darwin
python3 bench/micro.py
for arch in aarch64 x86_64; do
  for variant in lean_zip faster; do
    VARIANT=$variant python3 bench/ports.py "$arch"
  done
  python3 bench/check_ports.py "$arch" --render
done
```

Running x86_64-apple-darwin binaries requires Rosetta. Run the generated exprc `program.elf` on x86 Linux. To replay identical scene bytes, run the following commands from `build/bench`.

```bash
aarch64/ray.bin save desk 160 90 > desk.scene
for a in aarch64 x86_64; do
  "$a/claim.bin" <desk.scene > "$a/fixed.ppm"
done
cmp aarch64/fixed.ppm x86_64/fixed.ppm
```

## Linux workspace

Use an isolated workspace for build outputs and caches. Keep the scripts in `bench/`. By default, `remote_ports.sh` reads `upstream/rattle`. Set `RATTLE_SRC` to use an exported copy with third-party sources and symlinks. After both builds, `official.sh` runs tests and invokes `compare.py`. The official compression driver times seven runs after warm-up on a shared 1 MiB input. Rendering compares images and median process times over three runs of `claim` with identical serialized scenes, including startup and I/O. Compare language implementations on the same host. CPU, OS, threading, math libraries, and translation can all affect cross-host timings.

Check out the pinned revision in `upstream/` and copy `bench/linux.sh` to the workspace root. Adjust CPU IDs 60–71 to match your host.

```bash
taskset -c 60-71 bash linux.sh >linux.log 2>&1 &&
bash bench/remote_ports.sh >rust2.log 2>&1 &&
bash bench/v3.sh >v3.log 2>&1 &&
taskset -c 60-71 bash bench/official.sh >official.log 2>&1 &&
echo 'comparison complete' >>official.log &&
taskset -c 60-71 python3 bench/small.py
```

On the Mac, set the SSH destination and the remote workspace path for `collect.sh`, `pull.sh`, `package.sh`, and `status.sh`. Use an absolute path or a path relative to the remote home directory.

```bash
export RATTLE_SSH_HOST=user@example.org
export RATTLE_REMOTE_DIR=workspace/rattle-3237c149
```

For local defaults, put the destination on line one and the directory on line two of the ignored file `.mac-tools/benchmark-host`. Setting `RATTLE_SSH_HOST` bypasses this file. The collection script also requests `lean.log` from a separate rebuild of lean_deflate and the download log `fetch.log`. Remove those two entries if your run lacks them. After building the Mac ports, run the following commands from the repository root.

```bash
bash bench/collect.sh
bash bench/pull.sh stairs town room desk hall
ffmpeg -v error -y -i build/official/room-hd.ppm build/official/room-hd.png
python3 bench/final_report.py
```

## Render the town animation

Run `python3 bench/town.py` on an Apple Silicon Mac after building the ARM64 Rust port above. Use a Python environment with Pillow and animated WebP support, and install FFmpeg with libx264. The script saves the upstream town scene, moves the camera through 73 positions, and passes each scene to the Rust port of `claim`. It reverses the sequence for a seamless eight-second loop. Outputs are `docs/town.webp` and `build/town.mp4`.

For the published animation, the first view matched the official Linux x86-64 renderer running `demo fast town 640 360`. Views 36 and 72 matched the official `claim` executable on identical serialized scenes. The checks compared uncompressed PPM files before encoding.
