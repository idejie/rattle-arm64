# From radix scatter to the closure predicate

The Lean 4.19.0 model uses only the standard library. It accepts any list of
triangles with three unsigned 32-bit coordinates per row. The main theorem
checks a mathematical algorithm, with no hypothesis that the input or the
sort result is ordered.

```lean
theorem checked_closure (scratch : Nat → Radix.Buffer) (n : Nat) (tris : List Triangle)
    (capacity : tris.length ≤ (2^63-1)/24) :
    Radix.SortBounds (edges tris) scratch ∧
    (isClosed scratch n tris = true ↔ Closed n tris)
```

The capacity is the native entry guard for three eight-byte keys per triangle.
The equivalence alone holds without that bound in the list model. The relation
`Closed` expresses range validity, uniqueness of directed edges, reverse
membership and exclusion of self-loops. Bob's original contract asks only for
the forward implication. The equivalence is for the modeled implementation.

## How the proofs connect

1. [Radix.lean](Radix.lean) defines stable digit buckets as lists of subsequences.
   The union is a permutation with multiplicities. Each pass extends the ordering
   from lower digits to the next digit. Removing common bits subtracts the same
   constant from every key. Both the two-pass masked order and the six-pass
   11-bit order therefore give the original unsigned order.
2. [Scatter.lean](Scatter.lean) implements a histogram, exclusive scan and
   cursor-based scatter over functional buffers. The invariant records every
   element already written in each bucket. Distinct bucket intervals are
   disjoint. Every write is in bounds and the resulting list equals the stable
   bucket construction for arbitrary initial destination contents. The dense
   implementation needs only one more bin than the maximum half-mask. The
   sparse implementation uses 2,048 bins. The proof bounds each digit, scan
   and scatter independently of the data distribution.
3. [Closure.lean](Closure.lean) proves binary search equivalent to membership
   on ordered lists. Both branches retain the same rounded-up half-length used
   in the LLVM runtime. The proof handles overlapping halves for odd lengths.
   It proves that adjacent duplicate detection is sufficient, transports
   membership and uniqueness through the permutation, and combines the result
   with the range and reverse-edge checks.

## Run the checks

Use the [upstream export and toolchain instructions](../docs/bob-rtm.md) for
the theorem, Bob checkout and Z3 environment. Install [Lean 4.19.0](https://github.com/leanprover/lean4/releases/tag/v4.19.0)
and put its bin directory on PATH or set LEAN to the executable's absolute path.
From the repository root run

```sh
build/smt/bin/python bench/bob_native.py --check-composition \
    --theorem build/mir/kernel.theorem --inspect build/mesh/part.obj build/mesh/gear.obj
```

The command builds the ARM64 library, runs the linked instruction and arithmetic
checks, rebuilds the Lean modules in a fresh directory and audits the theorem
types and dependencies. The allowed axioms are propext, Classical.choice and
Quot.sound. It also runs [the same model](Run.lean) through the Lean interpreter
and compares 19 small meshes with the compiled function. One of the cases has
three distinct directed edges and reverse membership but includes a self-loop.

For a standalone model check, use the same version of Lean and run

```sh
mkdir -p build/proofs
export LEAN_PATH="$PWD/build/proofs"
for name in Radix Scatter Closure; do
    lean -DwarningAsError=true -o "$LEAN_PATH/$name.olean" "proofs/$name.lean" || exit 1
done
printf '3 0 1 2 2 1 0\n2 0 0 1\n' | lean --run proofs/Run.lean
```

The two outputs should be true and false, respectively.

## What remains trusted

The definitions are handwritten translations of the algorithm and of Bob's
predicate. The machine checks separately model parts of a reviewed linked image.
A theorem relating the actual instruction stream, heap, control flow and calling
convention to these Lean functions is still missing. In particular the model uses
unbounded natural arithmetic, an abstract immutable input and separate functional
buffers. The buffer bounds constrain indices and allocation sizes without
modeling address provenance, allocation failure, clearing or deallocation.
The upstream AnTT artifacts are checked separately. The ARM64 manifest retains
`verified: false`.
