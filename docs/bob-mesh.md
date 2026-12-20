# Checking Bob meshes on Apple Silicon

The [Rattle adapter](../bench/bob_mesh.rt) checks vertex ranges, encodes directed edges,
rejects loops and duplicates, and checks reverse edges. It uses Bob's original
`pack` and `flip` from [38c5000](https://github.com/Bndrwe/bob/blob/38c5000dbf6ed1eefd38a730b6f7eb4f13010538/kernel/src/lib.rt).
A [C++ adapter](../bench/bob_mesh.cpp) allocates a buffer, checks each access and sorts the keys.
The Python runner loads the ARM64 Mach-O library and supplies vertex indices.

This tests indexed edge closure. It does not detect intersecting geometry, evaluate
coordinates, or establish vertex manifoldness. The full Bob application and its original
slice and Vec implementation remain outside the Mac compiler subset.

## Inspect a mesh

Run from this repo on Apple Silicon with Xcode command line tools, Python 3.10+
and a checkout of Bob at the revision above in `../bob`. Use `--bob PATH` for another location.
The first two example commands after setup use a separately installed Bob CLI to generate fixtures.
You can supply your own OBJ files instead.

```sh
./mac/setup.sh
mkdir -p build/mesh
echo 'p = box(4,2,0.4) | cut(cyl(0.5,0.6,segs=64))' | bob eval --json --out build/mesh/part.obj -
bob eval --json --out build/mesh/gear.obj ../bob/examples/gear_train.pipe
python3 bench/bob_mesh.py --inspect build/mesh/part.obj build/mesh/gear.obj
```

The runner rebuilds the optimized library in `build/mesh/arm3.dylib`. The reader expects
positive OBJ vertex indices and triangulates polygon faces as fans. Use triangles or
convex faces. It treats the file as one indexed mesh and never welds coincident vertices.
The tested exports contained 272 triangles from the cut box and 372 from the shafts
object in the gear example. Both passed, and both failed after dropping or duplicating a triangle.

## Reproduce the comparison

```sh
source mac/env.sh
export RUSTUP_TOOLCHAIN=nightly-2026-08-15
python3 mac/test_native.py
python3 bench/bob_mesh.py build/mesh/part.obj build/mesh/gear.obj
```

The [runner](../bench/bob_mesh.py) checks the kernel digest, extracts the original algorithm
and strips Rattle contract annotations for the Rust reference. Rattle at -O0 and -O3
agreed with optimized Rust on 6,110 inputs including all 4,096 two-triangle meshes over
four vertex IDs, fixed boundary cases, shuffled tetrahedra, missing faces and both OBJ fixtures.

| Apple M5 Max, 10,000 triangles | Median elapsed time |
| --- | ---: |
| Rattle -O3 with C++ storage and sorting | 0.594 ms |
| Rust -O3 with overflow checks | 0.468 ms |

The benchmark shuffles 2,500 disjoint tetrahedra. Timings include the foreign call,
allocation, sorting and checks, excluding compilation and input parsing. After warmup,
nine rounds alternate order. The hybrid implementation took about 27% longer in this run.
Both the algorithm and sorting implementation differ. [Raw milliseconds](benchmarks/bob-mesh.json)

## Verification limits

Run `build/smt/bin/python bench/bob_mesh_proof.py` with the Z3 environment from
[the edge experiment](bob-edges.md). The [lemma checks](../bench/bob_mesh_proof.py)
model two arguments independently of the compiler.

* After duplicate and self-edge rejection, each unordered pair contributes at most
  one key in each direction. Searching only the smaller key's reverse rules out
  forward-only pairs. The difference in totals counts reverse-only pairs, so equality
  rules those out as well. Removing the equality condition admits a counterexample.
* On strictly increasing keys the binary search keeps the matching index in its
  window, uses a valid midpoint and strictly decreases the window size. A successful
  result requires a final equality check.

These are mathematical models with explicit assumptions. They do not certify the adapter,
its host callbacks, sorting, or generated instructions. The separate official Linux proof
covers the original Bob source. The Mac reference frontend still lacks a proof link to that verdict.
