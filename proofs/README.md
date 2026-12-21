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

## Linked instructions

For each checked library, [the extractor](../bench/linked_lean.py) writes
`<library>.lean` with the binary digest, selected instruction words and loop
addresses. Lean checks the concrete decodings by reduction. The generated
`Linked.checked` theorem quantifies over all inputs satisfying the capacity
bound and all scratch buffers. It proves that the resulting hybrid evaluator
returns true exactly when `Closure.Closed` holds.

| Module | Machine behavior | Refinement |
| --- | --- | --- |
| [A64](A64.lean) | Three shifted OR instructions, a rotation, a binary search loop and final load and compare | Packed edges, reversal and search over a bounded nonempty window |
| [A64Scan](A64Scan.lean) | Six sparse and two dense in-place histogram scans | Every completed prefix contains the exclusive sums and the remaining cells retain their original values |
| [A64Pairs](A64Pairs.lean) | Pair loads, early rejection and decrementing loop | Adjacent distinctness and composition with sorting and reverse lookup |

## Sorting refinement

The generated `Linked.sorted` theorem relates `A64.Data.machineSort` to
`Radix.runtimeSort` for any list of 64-bit keys with `length * 8 < 2^63`
and arbitrary destination buffers. It includes the raw-word checks for the
mask reduction and all eight radix stages. `Linked.checked` uses this same
sort evaluator for the closure predicate.

| Module | Checked behavior |
| --- | --- |
| [A64Data](A64Data.lean) | Decode paired and scalar loads, bit fields, masks, histogram reads, wrapping increments and writes in program order. Check loop control encodings and back edges. |
| [A64Groups](A64Groups.lean) | Compose unrolled groups and tails. Relate positive, negative and decrementing 64-bit counters to termination. Prove frequency counts and stable scatter with bounded cursors. |
| [A64Neon](A64Neon.lean) | Execute four two-lane vector pairs per iteration, combine lanes horizontally and handle the scalar remainder. Prove equality with the list OR and AND reductions. |
| [A64Sort](A64Sort.lean) | Relate each decoded digit to its radix position. Compose counts, in-place scans and scatter into two dense or six sparse passes, then substitute the result into mesh validation. |

The original optimized library contributes 642 instruction words in 42 loop
traces and 12 more in the horizontal reduction. Counts include loop branches.
The reduction handles zero to seven trailing keys. Bulk count groups consume
five or six keys. Bulk scatter groups consume three or five. The scalar tails
process one key per iteration.

The interpreter proposes decoded operations for the 32 count and scatter
loops. Lean checks each proposal against its words with `decide`. A second
proof reduces each register and buffer transition to the ordered sequence
of scalar updates for arbitrary source keys, initial scratch registers, mask,
histogram and destination. This includes repeated buckets and delayed stores.
The proof of stream equivalence then removes the group boundaries. The
existing bounds on counts and output positions justify 64-bit increments.

Loop traces retain physical PCs. Lean checks alignment,
successors, signed branch offsets, the duplicate exit and conditional back
edges, including any intervening NOPs and direct jumps. The emitter supplies
the other block boundaries and the order of the straight-line instructions.
The digest is provenance metadata. Rebuild the certificate when changing the
library, since replaying a saved theorem only checks its embedded words.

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

To test relocation, run the following after the composed check. The test
swaps the two functions, moves the search blocks and inserts jumps and padding.
It reruns both checkers and the 19 comparisons. Four independently reassembled
mutants change a rotation, redirect a branch, insert a store or add an undefined
instruction. The certificate tests also mutate the rotation, back edge,
duplicate result, histogram store, count increment, scatter value, NEON source
lane and horizontal extract offset. The two data-flow mutants receive freshly
decoded witnesses, so their rejection exercises the semantic equality itself.

```sh
build/smt/bin/python bench/test_arm_cfg.py build/mir/native3.dylib
```

To replay the generated certificate and the standalone model, run

```sh
mkdir -p build/proofs
export LEAN_PATH="$PWD/build/proofs"
for name in Radix Scatter Closure A64 A64Scan A64Pairs A64Data A64Groups A64Neon A64Sort; do
    lean -DwarningAsError=true -o "$LEAN_PATH/$name.olean" "proofs/$name.lean" || exit 1
done
lean -DwarningAsError=true build/mir/native3.dylib.lean
printf '3 0 1 2 2 1 0\n2 0 0 1\n' | lean --run proofs/Run.lean
```

The two outputs should be true and false, respectively.

## What remains trusted

The decoder, instruction semantics and translation of the mesh predicate are
handwritten. Python and otool locate the words and associate them with the
intended control-flow regions. The evaluator initializes registers at block
boundaries and uses relative addresses and separate functional buffers.
The sort theorem covers a structured execution of the extracted loops.
It assumes live base pointers, disjoint arrays, a cleared histogram, correct
loop entry and pass order. The scheduler computes the bulk quotient and
remainder in Lean. It models source advances with list slices and expresses
the dense threshold test directly. Register setup, reciprocal division,
allocation and inter-block transfers still need a proof over a common
machine state. The NEON template checks the exact supported vector and
horizontal operations, including register roles. Different register allocation
or unroll factors can require new rules. Separate Z3 checks cover selected
transitions under assumed entry states. Lean does not import those results.

A complete proof needs a common machine state across the remaining blocks,
including the Darwin ABI, allocation, zeroing, valid pointer ranges, cleanup
and return. The upstream AnTT artifacts are checked separately. The ARM64
manifest retains `verified: false`.
