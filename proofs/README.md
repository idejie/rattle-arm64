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

## Sort function contract

`Linked.function_result` combines the recovered code checks with a theorem
about the structured function evaluator `executeSort`. It quantifies over
the incoming registers, stack pointer, heap, fresh allocation addresses,
caller-saved register results and arbitrary reference scratch buffers.
For a normal return the theorem guarantees the following properties.

* The input array at the original x0 address equals `Radix.runtimeSort`.
* SP and x19 through x29 are restored. The modeled return PC is the incoming LR.
* The allocation trace respects the ownership protocol and ends empty.
* Cells outside the input, temporary buffer, histogram and stack frame are unchanged.

[Schedule](A64Schedule.lean) proves the high product and shift quotients for
widths 3, 5 and 6, the residue correction and the zero-bulk branch. The loop
evaluator uses those bulk boundaries. The dense test models the high and low
mask comparison, conditional compare and unsigned branch.

[Heap](A64Heap.lean) uses one map of byte addresses to aligned 64-bit words.
It writes each phase back before reading the next one. Alternating the source
and temporary regions returns the final result to the source after two or six
passes. The frame theorem covers addresses outside all three regions.

[Function](A64Function.lean) models the five stack pair saves, 80-byte frame,
register installation, stack reloads, short return and final tail call to free.
The sort skips allocation for length zero or one. On longer inputs malloc
reserves eight bytes per key. Calloc clears the histogram and bzero clears it
between passes. The function frees the histogram first and tail-calls free on
the temporary buffer. Separate lemmas describe the traps for null results from
either allocator. These paths have no normal return guarantee.

[Shell](A64Shell.lean) checks a normalized instruction sequence with loop and
runtime tokens. On the current library this contains 462 entries. Lean also
checks alignment and physical branch displacements for 50 transfers outside
the loop traces. Python supplies the association between addresses, roles and
stub names. The checker expects the reviewed scheduling and register patterns.

## From physical instructions to basic blocks

[The exporter](../bench/arm_steps.py) also writes the contiguous words of
`_sort` in address order to `Linked.image`. The image keeps padding, branch
immediates and the four external stub addresses. This representation is
independent of the order used for the structured loop witnesses.

[The small-step interpreter](A64Step.lean) implements the integer, memory,
pair and NEON subset used here. It tracks the PC, SP, general registers,
two-lane vectors, NZCV, shared word memory, call log and trap state.
[The block theorem](A64Blocks.lean) equates a fold over any successfully
decoded block with exactly as many single steps as instructions. It preserves
the entire resulting state, including the destination selected by a branch.
A block ends at a control transfer, a trap or the chosen instruction limit.
`path_sound` composes these equalities across blocks and external calls.
An unknown word in the image cannot execute as a runtime call.

| Linked theorem | What Lean establishes | Required evidence |
| --- | --- | --- |
| [machine_result](A64Whole.lean) | Starting at the symbol, the machine returns to LR after exactly `body.cost xs` steps with restored SP and x19–x29, the expected calls and the radix output | Entry ABI, including the conditional allocator contract |
| [sort_outcome](A64Outcome.lean) | Every call under `CallABI` agrees with the modeled return or reaches the allocation trap with the same call history. |
| [mesh_range](A64MeshRange.lean) | Starting at the symbol, the scan reaches the allocation block exactly when all vertices are in range. |
| [mesh_edges](A64MeshEdges.lean) | The edge allocator traps on null or the caller enters the sort symbol with the exact array from `Closure.edges`. |
| [mesh_entry and mesh_reject](A64MeshEntry.lean) | The physical entry preserves the triangle slice and establishes the range-loop ABI, or rejects a null nonempty or oversized slice. |
| [sort_refinement](A64Refinement.lean) | Physical execution and `executeSort` agree on the returned array, PC, SP, x19–x29 and calls. The calls satisfy the ownership protocol | Same ABI and the linked kernel certificate |
| [short_result](A64Return.lean) | Entry through stack spills, length test, reloads and RET preserves all general registers, SP, calls and the input array | Length below two, live entry, bounded registers, valid disjoint stack and array |
| [mask_result](A64Mask.lean) | NEON reduction, horizontal fold and optional scalar tail compute the OR and AND masks | Initialized vector cursor and valid source |
| [loops_result](A64Loops.lean) | The chosen two or six passes produce the radix result in the source array after an exact number of steps | Initialized mask entry, at least two keys, valid separated buffers and successful allocation contracts |
| [count_result](A64CountBudget.lean) | All 16 bulk and tail loops terminate at the fall-through PC, increment the histogram and preserve memory outside it | Live cursor, complete groups, disjoint valid word spans, bounded keys, digits and counters |
| [scatter_result](A64Scatter.lean) | Each physical scatter loop terminates, writes in bounds, preserves the order of equal digits and leaves all words outside the histogram and destination intact | Valid disjoint aligned spans, a bounded register state, complete groups and a consistent partial pass |
| [execution_bound](A64Budget.lean) | Every successful dynamic-budget run has a single-step witness of at most 64 times the number of available transitions | A successful run, including an observable trap |
| [scan_result](A64Prefix.lean) | Each of the eight physical prefix loops writes every exclusive sum and reaches its fall-through PC after exactly the bin count times the padded block length | Initial scan state, nonwrapping histogram and bounded sums |
| [tail_result](A64Tail.lean) | From the first reload, the machine pops the frame, branches to free and returns to the reloaded LR with the post-pop SP, memory and x19 through x29 | Live state at the reload block and the atomic free contract |
| [validated_result](A64Run.lean) | A particular execution reaches the caller with the expected output, SP, saved registers and allocation protocol | Normal contract and a successful comparison with the structured evaluator including call history |
| [checked_simulation](A64Validate.lean) | The machine and structured evaluator agree on the result array, PC, SP and saved registers for a checked execution | Normal contract and a successful run against a merge-sort reference proven equal to the radix model |

The scan proof inducts over arbitrary histogram contents. The invariant
tracks the running total, offset, loop PC and every bin before and after
the current position. Padding contributes to the step count. Python proposes
the loop addresses and instruction lists. Lean checks them against the image.
The generic block theorem is independent of register allocation. The linked
witnesses still expect the reviewed instruction patterns.

### Histogram count from physical words

Each stage has a bulk loop of five or six keys and a scalar remainder
loop. The certificate reuses the ordered data operations from the stage
proof. [Instruction expansion](A64CountStep.lean) specifies the exact
registers, address scales and paired load offsets. Lean compares the entire
expanded body and latch with the physical decode, retaining NOPs for timing.
It checks [the address sequence](A64CountGroup.lean) independently of
the final histogram. Each digit must select a valid bin twice, first for
the read and then for the incremented value. The [memory relation](A64CountMem.lean)
covers the remaining source span, current histogram and every word address
outside the histogram. It permits repeated keys and nonzero starting counts.

[The cursor invariant](A64CountLoop.lean) tracks the pointer bias, mask,
remaining keys, negative bulk counter and scalar countdown. The branch
condition follows from 64-bit subtraction and comparison. The
[loop induction](A64Count.lean) consumes one group at a time. For group
width `w`, input length `w*k` and physical loop length `L` including the
back edge, the result is reached after exactly `k*L` single steps. For
zero groups the cursor starts at the exit. The initial histogram plus
the digit counts must fit in a word. [The dispatcher](A64Launch.lean) and
[the pass proof](A64Pass.lean) establish the bulk and scalar entries.

### Stable scatter from physical words

Each of eight stages has a three- or five-key bulk loop and a scalar tail.
The exporter binds both to the physical words using the same stage witnesses
as the structured proof. [Instruction expansion](A64ScatterStep.lean)
checks the alternating destination register, the paired loads and the
post-indexed pointer updates. [The store trace](A64ScatterGroup.lean)
records the index and value of every destination store in program order.
The certificate checks this list against successive digit cursors. This
covers the five-key sequence that delays a store until after the next
histogram read. The [memory invariant](A64ScatterMem.lean) keeps the
source, histogram and destination disjoint, aligned and nonwrapping.

Write the full input as `seen ++ xs ++ later`. The histogram initially
contains the exclusive prefix sums for the full input plus the per-digit
counts of `seen`. The destination already holds that prefix in stable
order. For the first bulk loop, `seen` is empty. For a scalar tail,
`later` is empty. The [prefix lemma](Scatter.lean) allows the two loops
to share this invariant. The current loop must have an integral number
of groups. With zero groups its cursor already points at the exit.

[The latch proof](A64ScatterLoop.lean) covers a forward counter, a negative
counter and a scalar countdown. [The induction](A64ScatterPass.lean)
consumes one group and preserves the bounds needed by the remaining stores.
For each occurrence of rank `i` in digit bucket `j` of `seen ++ xs`,
[the result theorem](A64Scatter.lean) identifies its physical address as

```text
destination + 8 * (exclusivePrefix[j] + i)
```

The entire eight-byte slot fits in the destination. The proof also gives
the final cursor of each bucket, exact contents of the destination including
untouched slots, and a frame property for the rest of word memory. It derives
successful execution and the exact number of steps from the entry invariant.
[The scatter dispatch](A64Dispatch.lean) and [store proof](A64Store.lean)
connect these states, including the paths that skip a loop.

[The replay suite](A64ScatterReplay.lean) runs two cases per loop, with
all keys in one bucket or split across buckets. Distinct descending tags
make tie order observable. It checks the source, destination, histogram,
guards, trap state and exit PC. The suite changes the value, base and index
registers of the first output store in each loop and executes each changed
body. It also shifts each back edge and checks the physical block witness.

### Composing all 42 loops

The image contains two alternative schedules. The total counts distinct
physical back edges across both schedules. A single run follows one schedule
and can skip bulk or remainder loops.

| Loop family | Shared | Six sparse passes | Two dense passes | Total |
| --- | ---: | ---: | ---: | ---: |
| NEON and scalar mask reduction | 2 | 0 | 0 | 2 |
| Histogram count | 0 | 12 | 4 | 16 |
| Exclusive prefix scan | 0 | 6 | 2 | 8 |
| Stable scatter | 0 | 12 | 4 | 16 |
| **Total** | **2** | **30** | **10** | **42** |

The [mask induction](A64MaskPass.lean) consumes eight keys per vector
iteration. [The horizontal fold](A64Mask.lean) combines the lanes and tests
whether any keys remain. The scalar loop consumes one key per iteration.
Short inputs enter scalar setup directly. Both paths establish the same
OR and AND masks without changing the source memory.

[The pipeline](A64Pipeline.lean) follows the temporary allocation, mask
comparison, histogram allocation and first count dispatch. [Each pass](A64Pass.lean)
feeds the counts into the scan and the exclusive offsets into stable scatter.
[The bridge](A64Chain.lean) follows the reset call, swaps the roles of the
buffers and establishes the next count entry. [Induction on the remaining
passes](A64Series.lean) carries the live registers and memory across those
boundaries. Both schedules have even length, so the final output occupies
the original source array.

The linked instance of [loops_result](A64Loops.lean) assumes the following.

- [InputState](A64Start.lean) supplies at least one key, a live machine,
  x19 and x22 holding the source and length, bounded 64-bit keys, and
  nonzero runtime addresses matching disjoint, aligned, nonwrapping spans.
  The histogram size must match the chosen schedule. The linked theorem
  further requires at least two keys.
- [MaskEntry](A64Pipeline.lean) supplies the starting PC and x8 offset.
  For fewer than eight keys it requires the empty scalar accumulators.
  Otherwise it requires the reduced vector seeds, x9 pointer and x10 counter.

Under those hypotheses Lean derives successful execution after exactly
`loops.steps xs` modeled steps, including padding and atomic runtime steps.
At `loops.exit xs` the trap flag is clear and the source array equals
`Radix.runtimeSort xs scratch` for any model scratch buffer. The theorem
does not assume a successful interpreter run. Its endpoint precedes cleanup.

[Instruction replays](A64PassReplay.lean) independently check 31 mask paths,
96 individual passes, 72 adjacent pass pairs and 24 complete schedules per
image. The last group includes both schedule choices at each of 12 lengths.
It checks the predicted exit PC, trap flag, guard words and a merge-sort
reference after exactly the predicted number of steps.

### From sort entry to the caller

The two entry-to-caller theorems quantify over all initial states satisfying
[ABI](A64Whole.lean) and every reference scratch buffer. The proof starts
at `image.start`. It derives successful execution directly by composing
small steps. Neither a fuel parameter nor a successful comparison run is
a premise. The exact cost includes padding, branches and one modeled step
per executed runtime stub. It measures interpreter transitions, not cycles.

| Stage | Physical proof |
| --- | --- |
| Save and branch | [Entry simulation](A64Return.lean) spills five register pairs to an 80-byte frame. Lengths zero and one reload the frame and execute RET without allocating. |
| Initialize | [Prologue](A64Prologue.lean) copies x0 and x1 to x19 and x22. The length test selects scalar seeds or eight vector seeds, the aligned-down length, biased pointer and countdown. |
| Protect the frame | [Restricted fetch](A64Quiet.lean) rules out SP writes and external calls in pass bodies. Every accepted trace lifts to the original instruction semantics. [Series induction](A64Series.lean) carries that result and the memory frame through every reset and buffer swap. |
| Reach cleanup | [Loop composition](A64Loops.lean) identifies x20 as the temporary allocation and x21 as the histogram. Both dense exits and the sparse bulk exit reach the shared cleanup block directly. The sparse scalar exit takes an additional branch. |
| Restore and return | [Cleanup](A64Cleanup.lean) frees the histogram, moves the temporary pointer to x0, reloads the saved words and tail-branches to free. [Reload](A64Reload.lean) combines the ten saved words with live x27 and x28. The final stub resumes at the incoming LR. |

The machine call log is newest first. The theorem preserves any prior log
and appends the new chronological trace in reverse order at its head. For
two or more keys, the trace contains malloc, calloc, one dense or five sparse
bzero calls, free of the histogram, then free of the temporary array.
[Refinement](A64Refinement.lean) proves equality with the model trace,
including addresses and sizes, and uses the ownership proof to show that
no allocation remains outstanding.

The entry assumptions are explicit.

- Execution starts live at the recovered symbol. Register values fit in
  64 bits. SP is 16-byte aligned and satisfies `80 ≤ SP < 2^64`.
- x0 addresses the input, x1 is the key count and x30 supplies the return
  address. Keys fit in 64 bits, the byte length is below 2^63, the source
  end is strictly below 2^64 and the source misses the saved frame.
- At length two or above, the three buffers have nonzero, aligned bases,
  strictly nonwrapping ends and pairwise disjoint spans outside the frame.
  The histogram size follows from the input masks. The environment supplies
  successful allocation addresses and the modeled volatile clobbers.

The result gives the state after the exact number of steps. The separate
runner also checks that a continuation is outside the image and stubs.
The theorem does not assert equivalence of all volatile registers, vector
state or flags, nor does it model faults inside system libraries.

[Boundary replays](A64PassReplay.lean) exercise 22 complete calls per image,
including short returns and both schedules. They start with nonzero vector
contents, distinct saved registers, a prior log and guards around the frame
and buffers. Each replay checks the predicted step count against the actual
return state. Nine additional mutations change one instruction in each
entry or exit block and must fail the decoded block comparison.

### Allocation failures

[Linked.sort_outcome](A64Outcome.lean) starts at the same symbol and supplies
a witness after exactly `outcomeCost` modeled steps. Under `CallABI`, only
the successful nontrivial case requires the full three-buffer layout.
For two or more keys the temporary result must fit in a machine word.
[The failure proof](A64Failure.lean) follows the call, atomic allocator
stub, zero test and branch through any padding to the decoded BRK.

| Condition | Calls made before termination | Outcome |
| --- | --- | --- |
| Fewer than two keys | None | Return to LR |
| Null temporary buffer | malloc(8 × count) | Terminal trap |
| Null histogram after a successful malloc | malloc(8 × count), calloc(1, 8 × bins) | Terminal trap |
| Both allocations succeed | Full normal trace above | Return to LR |

Both traps preserve the input and prior call history. RAM equals the state
after the prologue spills. SP remains 80 bytes below its entry value and
there is no next step. A failed calloc leaves the temporary allocation
outstanding. The proof claims no unwinding, recovery or process cleanup.

### Mesh entry

[Linked.mesh_entry](A64MeshEntry.lean) covers the linked `_rattle_entry`
for Bob's `is_closed(tris: &[[u32; 3]], vertex_count: u32)`. x0 is the slice
base, x1 is the triangle count and w2 supplies the vertex count. The upper
half of x2 is irrelevant. The [slice relation](A64Slice.lean) reads three
little-endian u32 values at offsets 0, 4 and 8, with stride 12. It requires
four-byte alignment, a nonwrapping span with the specified contents and
separation from the frame. The aligned 48-byte frame saves x22, x21, x20,
x19, x29 and x30. At the first range-loop instruction x8 holds 12, x9 the
base and x12 the count. Every component address lies inside the preserved
slice and the space for three 64-bit keys per triangle is below 2^63 bytes.

`Linked.mesh_reject` needs the stack contract but no readable triangle
storage. A count above floor((2^63 − 1) / 24) or a null base with nonzero
length reaches the terminal BRK before any triangle load. Null with zero
length passes the guards. These checks cannot validate an arbitrary nonzero
pointer.

[Boundary tests](A64BoundaryReplay.lean) replay 24 allocator cases and 12
mesh entries per image. Counts at the limit exercise control flow only.
Two-row fixtures check both possible four-byte offsets in a 64-bit word.

### Range checks and edge construction

`Linked.mesh_prefix` composes the entry, scan and edge builder for the
linked caller. The proof uses existential finite step counts with no fixed
execution budget. The caller must satisfy `Mesh.Arguments` and the stack
contract. An invalid slice guard is handled separately by `mesh_reject`.

1. [Range induction](A64MeshRange.lean) follows each little-endian load,
   unsigned comparison and conditional branch. The last comparison uses
   the advanced cursor and decremented count. The proof preserves memory,
   SP, call history and registers outside x9–x13. An out-of-range vertex
   reaches the rejection block before any allocation. The following
   epilogue that returns false is outside the theorem.
2. [Allocation](A64EdgeAlloc.lean) proves that the call requests 24 bytes
   per triangle, with a minimum of one byte for the empty slice. The
   modeled allocator returns a machine word and may clobber x0–x17.
   A null result reaches the terminal BRK with the allocation logged.
   A successful result must be eight-byte aligned, nonwrapping, and
   disjoint from the input and saved frame for the active output span.
3. [One iteration](A64EdgeStep.lean) proves the three bounds checks and
   stores for `(a,b)`, `(b,c)` and `(c,a)`. Each key contains its first
   vertex in the high 32 bits. [Loop induction](A64EdgeLoop.lean)
   preserves unread rows and proves equality with `Closure.edges` in
   original triangle order, including repeated and degenerate edges.
4. [The handoff](A64MeshEdges.lean) follows both physical BL instructions
   for empty and nonempty arrays. At the linked sort symbol, x0 and x19
   hold the allocation base, x1 and x20 hold three times the triangle count,
   and LR points to the correct continuation. All word cells outside the
   output region retain their pre-allocation contents.

The caller and sort have separate instruction images and allocator
environments. The proof stops at the sort symbol. It does not execute
the callee in the caller image, establish its entire ABI, or prove the
duplicate scan, reverse lookup and return sequence.

[Replay checks](A64MeshReplay.lean) use two input alignments, four
lengths, all three offending vertex positions and both allocator results.
The 52 cases per image use a bounded diagnostic runner. Each non-padding
instruction in the 14 scan and builder fragments is also mutated in turn
and checked against the original decoded witness. The native ABI harness
injects a null edge allocation in a temporary library. It checks that
empty and valid slices trap and all six invalid vertex positions in two
rows bypass allocation and return false.

### Execution limits and diagnostics

For an image with `W` words and `n` input keys the conservative budget is

```text
W * (1 + n + max(2048, min(n, 65536))) + 16 + 1
```

The runner spends one unit per chunk of up to 64 instructions or per
fallback step. The last unit observes the exit. The formula allows up to
16 atomic calls. It charges each static word for straight-line execution,
streaming and scans. [The schedule lemma](A64Budget.lean) bounds the sum
given those visit limits. [The execution theorem](A64Meter.lean) proves
that a trace of this cost fits the budget. The exact single-step theorem
above establishes normal termination independently. Relating every such
trace to the conservative chunk budget remains a separate obligation.

For count loops, [budget_result](A64CountBudget.lean) proves both the
bound and successful execution from the loop invariant without requiring
a prior successful run. The proof splits long padded bodies at the runner's
64-instruction cuts and proves each cut precedes the exit. The meter
distinguishes exhaustion, invalid fetch or instruction, runtime rejection,
traps and normal exits. Its state projection equals the original interpreter.
Increasing fuel preserves any completed outcome.

The continuation must be aligned and outside the image and stubs.
Nine runs cover lengths 0, 1, 2, 7, 8, 9, 13, 31 and 12,001. The first six
also compare call histories. The large dense case has one key of 12,000
and 12,000 zeros. The test reproduces exhaustion at the old 24,000-chunk
limit and checks the dynamic run against the proven reference. Other
negative tests cover invalid continuations, an undefined instruction,
a reversed condition, a changed scatter value and each of 16 shifted
count back edges. Four forced allocation failures check traps and call logs.
These runs use Lean's evaluator and supply regression evidence only.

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
build/smt/bin/python bench/test_sort_abi.py build/mir/native3.dylib
```

The checker also rejects a changed reciprocal, a damaged stack restore and
a substituted tail-call token. The [ABI probe](../bench/test_sort_abi.py)
reassembles the emitted assembly with a test caller. It checks x19 through
x29, SP, both array guards and the output against Python sorting. In separate
temporary libraries it makes each allocation return null and checks SIGTRAP
on dense and sparse inputs. Short inputs must still return normally.
The probe also calls the original library with a null empty slice and a
tetrahedron at both four-byte alignments, checks the vertex bound and
input preservation, and requires SIGTRAP for each invalid slice guard.

To replay the generated certificate and the standalone model, run

```sh
mkdir -p build/proofs
export LEAN_PATH="$PWD/build/proofs"
for name in Radix Scatter Closure A64 A64Scan A64Pairs A64Data A64Schedule A64Groups A64Neon A64Sort A64Heap A64Function A64Shell \
    A64Step A64Blocks A64Run A64Short A64Return A64Validate A64Tail A64Prefix \
    A64Budget A64CountMem A64CountStep A64CountGroup A64CountLoop A64Count \
    A64Meter A64CountBudget A64ScatterMem A64ScatterStep A64ScatterGroup \
    A64ScatterLoop A64ScatterPass A64Scatter A64ScatterReplay \
    A64MaskBlock A64MaskLoop A64MaskPass A64Mask A64Handoff A64Transfer \
    A64Dispatch A64Route A64Enter A64Batch A64Store A64Bypass A64Pass A64Quiet \
    A64Reset A64Head A64Launch A64Chain A64First A64Select A64Alloc \
    A64Boot A64Start A64Connect A64Pipeline A64Series A64Loops \
    A64Prologue A64Reload A64Cleanup A64Whole A64Refinement A64Failure A64Outcome \
    A64Slice A64MeshEntry A64MeshRange A64EdgeStep A64EdgeLoop \
    A64EdgeAlloc A64MeshEdges A64MeshReplay A64PassReplay A64BoundaryReplay; do
    lean -DwarningAsError=true -o "$LEAN_PATH/$name.olean" "proofs/$name.lean" || exit 1
done
lean -s65536 -DwarningAsError=true build/mir/native3.dylib.lean
printf '3 0 1 2 2 1 0\n2 0 0 1\n' | lean --run proofs/Run.lean
```

The two outputs should be true and false, respectively.

## What remains trusted

The decoder, machine operations and translation of the mesh predicate are
handwritten. Python and otool recover control flow, resolve symbols and
associate the trace fragments with their roles. Lean checks the supplied
instruction images and proves the return and allocation failure outcomes of
`_sort` and the mesh caller through the branch into the sort symbol.
The proof does not certify Mach-O extraction, an arbitrary instruction
selection, the entire mesh caller or the MIR compiler. The older conditional
theorems remain useful for testing the executable runner.

The interpreter uses immutable code and a word map indexed by byte address.
Missing data cells read as zero. The model omits page faults, overlapping
unaligned accesses and process-level exceptions. Runtime stubs take supplied
allocation addresses and replace x0 through x17 with a supplied clobber
pattern before installing results. This abstracts away library internals.

The heap is a mathematical word map. The caller must provide valid, aligned,
nonwrapping, disjoint storage for the active arrays and stack. Normal paths
assume fresh non-null allocations and the stated Darwin call contracts. The
model uses the saved LR as the continuation of the final free. Neither the
allocator implementations nor the dynamic linker are verified. A trace of
calls proves the abstract ownership protocol. It cannot detect faults inside
a system library. The separate Z3 checks provide additional evidence under
their entry-state assumptions. Lean does not import their results.

The upstream AnTT artifacts are checked separately. The ARM64 manifest
retains `verified: false`.
