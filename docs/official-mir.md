# Compile official Rattle MIR on Apple Silicon

The binary MIR backend accepts crates from [upstream revision 3237c149](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle).
It indexes the function table by item ID, selects an entry, and decodes only reachable bodies.
The selected function determines the C wrapper. LLVM and Apple Clang produce a native
Mach-O library without a C++ translation step.

## Try the included crates offline

Use Python 3.10 or later and Xcode Command Line Tools on Apple Silicon.

```sh
./mac/rattle link mac/fixtures/generic/metrics.rtm --entry tally -O3 -o build/tally.dylib
python3 - <<'PY'
import ctypes as c
tally = c.CDLL("build/tally.dylib").rattle_entry
tally.argtypes = [c.POINTER(c.c_uint16), c.c_size_t]
tally.restype = c.c_uint64
data = (c.c_uint16 * 8)(1, 2, 3, 4, 5, 6, 7, 8)
assert tally(data, 2) == 20
PY
python3 mac/test_generic.py
```

The [source](../mac/fixtures/generic/metrics.rt) sums columns 1 and 3 of each
four-element row. The second argument counts rows. Select another function with
`--entry metrics::choose` or `--entry read_at` and adjust the C signature accordingly.
Omit the flag for a single function or an unambiguous main. The exported symbol is
always `rattle_entry`. The [mesh example](bob-rtm.md) uses the same compiler.

## Export a changed source and check its contract

The production frontend still runs in a bootstrapped upstream Linux workspace with
`bazel-bin/rattle`, core and std interfaces. Set `RATTLE_HOST` to a trusted SSH alias
and `RATTLE_WORKSPACE` to the absolute path of its Rattle Bazel workspace.
The command uploads the named file over SSH. Omit `--host` when running export on Linux.
For a custom Bazel installation pass `--bazel /absolute/path/to/bazel` on the frontend host.

```sh
src=mac/fixtures/generic/quantities.rt
mir=build/quantities.rtm
./mac/rattle export "$src" --host "$RATTLE_HOST" --frontend "$RATTLE_WORKSPACE" \
    --auto-proof -o "$mir"
python3 -m venv build/smt
build/smt/bin/python -m pip install z3-solver
build/smt/bin/python mac/rattle library "$src" --official-mir "$mir" \
    --theorem "$mir.theorem" --prove-contract -O3 -o build/quantities.dylib
build/smt/bin/python mac/verify_scalar.py "$mir" build/quantities.dylib
build/smt/bin/python mac/test_generic.py --prove
```

The [example contract](../mac/fixtures/generic/quantities.rt) specifies the 32-bit
value formed from two 16-bit inputs. The compiler emitted ORR with a left shift of
16 and RET on the test Mac. The solver checked all 2^32 input pairs symbolically.
The regression test changes the shift and requires a counterexample. It also
checks two incorrect postconditions, including one that would agree modulo 2^32.

* Export invokes official `rattle mir`. With `--auto-proof` it also builds a temporary
  single-file library with the upstream auto tactic and std dependency. Custom
  proofs and multi-file crates need their own upstream Bazel targets.
* The adjacent `.rtm.json` records the source and MIR hashes. A proof export also
  records the theorem hash. The library command checks those hashes, the theorem
  header and a unique byte match of the function table. Keep the receipt with the MIR.
  Use a trusted exporter and trusted files. Receipts are unsigned and matching bytes
  alone cannot authenticate a theorem. Direct link skips the source check.
* `--prove-contract` requires a proof export. It reads a single `#[total]` function
  with `ensures { result ≡ expression }` and checks the postcondition directly
  against the machine return value. The expression may use unsigned arguments,
  decimal constants, addition, multiplication and parentheses. The model widens
  intermediates to avoid wraparound and rejects expressions needing over 256 bits.
  This option includes `--prove-scalar`. Use the latter alone for MIR equivalence
  without checking the source postcondition.
* The optional [scalar checker](../mac/verify_scalar.py) independently interprets
  decoded MIR and linked A64 instruction words from nm and otool. It asks Z3 for
  any arithmetic fault or unequal return value. Only UNSAT permits publication
  of this build. A failed build may leave a previous output in place.
* The checker covers a subset of unsigned 8/16/32-bit scalar expressions, conditional
  assignments and straight-line W-register instructions. It assumes well-typed
  upstream inputs, the Darwin ABI, the decoder, instruction model, tools and solver.
  It does not verify memory, loops, calls, arbitrary LLVM output or the linker.
  The manifest records this limited result separately from `verified: false`.
  There is no composed AnTT proof for ARM64.

To repeat the online regression, run the following command in the checkout.
It sends the sample and a deliberately incorrect version to the same frontend,
checks that the latter fails its proof and tests a modified theorem locally.

```sh
build/smt/bin/python mac/test_proof_export.py --host "$RATTLE_HOST" --frontend "$RATTLE_WORKSPACE"
```

For plain compilation omit `--auto-proof`, `--theorem` and `--prove-contract`.
The crate name defaults to the source filename stem. Override it with `--crate`.
Use `--port-x86-linux` to explicitly retarget a Linux-only source.

## Backend boundaries

The library ABI accepts unsigned integers through u64, usize, booleans and immutable
slices of unsigned scalars or nested fixed arrays. Pass each slice as a pointer
and an element count. Callers must provide aligned, readable storage of the stated
size for the duration of the call. Results are unsigned integers or booleans.
The backend supports selected checked operations, direct monomorphic calls,
storage, blocks, loops, branches, switches and iteration. Standard library bindings
use version-specific item IDs. Vector storage, radix sort and search support u64.
A single iterator loop with a statically counted sequence of pushes can reserve its
output once. Other supported vectors grow on demand. Unknown operations, foreign
declarations and unsupported signatures can stop compilation. Treat inputs as
trusted compiler output. The decoder is not a general MIR validator.
