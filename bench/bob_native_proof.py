"""Independent arithmetic obligations for the ARM64 slice and sorting runtime."""
from z3 import (And, Array, BitVecs, Concat, Extract, If, Implies, Int, Ints, IntSort,
                LShR, Not, Or, Solver, Store, ULT, ULE, sat, unsat)


def prove(name, hypotheses, conclusion, expected=unsat):
    solver = Solver()
    solver.set(timeout=10000)
    solver.add(*hypotheses)
    if solver.check() != sat:
        raise AssertionError(f'{name}: infeasible or inconclusive hypotheses')
    solver.add(Not(conclusion))
    result = solver.check()
    print(name, 'counterexample:', result)
    if result != expected:
        raise AssertionError(name)


# The C caller supplies the advertised buffer. Check every byte offset in a row.
n, i, j = Ints('n i j')
valid = [0 <= n, 12*n <= 2**63-1, 0 <= i, i < n, 0 <= j, j < 3]
last = 4*(3*i+j)+3
prove('triangle byte offset', valid, And(0 <= last, last < 12*n, last < 2**63))
prove('missing column bound', valid[:-1], last < 12*n, sat)
prove('input-only guard is insufficient', valid, 3*n*8 < 2**63, sat)
prove('three pushes per row', valid + [24*n <= 2**63-1], And(3*(i+1) <= 3*n, 3*n*8 < 2**63))

# Given a histogram, each bucket occupies a disjoint half-open interval.
total, start, freq, used, next_start = Ints('total start freq used next_start')
bucket = [total <= 2**32-1, 0 <= start, 0 <= used, used < freq,
          start+freq <= next_start, next_start <= total]
prove('stable scatter bounds', bucket,
      And(start+used < next_start, start+used+1 <= total, start+freq < 2**32))
prove('successive positions increase', bucket + [i >= 0, i < used], start+i < start+used)

# Each digit is bounded by the OR of all digits in its pass.
a, b, other = BitVecs('a b other', 64)
hi = lambda x: Extract(63, 32, x)
lo = lambda x: Extract(31, 0, x)
prove('digit mask', [], And(ULE(hi(a & other), hi(other)), ULE(lo(a & other), lo(other))))
prove('constant bits preserve order', [(a & ~other) == (b & ~other)],
      ULE(a, b) == ULE(a & other, b & other))
# A stable high-digit pass preserves the earlier low-digit order on ties.
order = Or(ULT(hi(a), hi(b)), And(hi(a) == hi(b), ULE(lo(a), lo(b))))
prove('lexicographic order', [], order == ULE(a, b))
prove('unstable tie counterexample', [hi(a) == hi(b)], ULE(a, b), sat)
prove('reverse edge involution', [], Concat(lo(Concat(lo(a), hi(a))), hi(Concat(lo(a), hi(a)))) == a)

# For a sorted array with a match, track the last matching position.
# Reading <= key is equivalent to being at or before that position.
base, size, pos = Ints('base size pos')
window = [0 <= base, 1 <= size, base+size <= n, n < 2**64,
          base <= pos, pos < base+size]
half = size / 2
mid = base + half
prove('search window and termination', window + [size > 1],
      And(mid < n, 1 <= size-half, size-half < size, mid+size-half <= n,
          Or(And(mid <= pos, pos < mid+size-half), And(mid > pos, pos < base+size-half))))
prove('final matching index', window + [size == 1], base == pos)

# Binary MIR runtime uses 64-bit counts and six 11-bit passes for sparse keys.
limit = (2**63-1)//8
prove('64-bit histogram offsets', [total <= limit, 0 <= start, 0 <= used,
      used < freq, start+freq <= total],
      And((start+used)*8+7 < 2**63, start+freq <= limit))
mask = (a | b | other) ^ (a & b & other)
prove('varying bits preserve order', [], ULE(a,b) == ULE(a & mask,b & mask))
# Induct on stable passes. A tie on this digit preserves the lower-digit ordering.
less_equal = True
for shift in range(0,64,11):
    digit_a = LShR(a,shift) & 2047
    digit_b = LShR(b,shift) & 2047
    less_equal = Or(ULT(digit_a,digit_b), And(digit_a == digit_b, less_equal))
    lower_mask = (1 << min(64,shift+11))-1
    prove(f'pass {shift//11+1} order', [], less_equal == ULE(a & lower_mask,b & lower_mask))
prove('all sparse digits covered', [], less_equal == ULE(a,b))

# Counting and stable scatter for any fixed bucket. Track an arbitrary split
# of the input into digits below, equal to and above the selected bucket.

hist = Array('hist', IntSort(), IntSort())
digits, digit, watched, lower, equal, higher = Ints('digits digit watched lower equal higher')
ranges = [0 < digits, digits <= 65536, 0 <= digit, digit < digits, 0 <= watched, watched < digits]
parts = [0 <= lower, 0 <= equal, 0 <= higher, lower+equal+higher == i, i < n, n <= limit]


def increment(condition):
    return If(condition, 1, 0)


updated = Store(hist, digit, hist[digit]+1)
next_lower = lower+increment(digit < watched)
next_equal = equal+increment(digit == watched)
next_higher = higher+increment(digit > watched)
prove('count partition step', ranges+parts+[hist[watched] == equal], And(
    updated[watched] == next_equal, next_lower+next_equal+next_higher == i+1,
    0 <= next_equal, next_equal <= n))

# Prefix scan converts the current frequency to a starting position while
# preserving every other bucket, including already scanned positions.
prefix, remaining = Ints('prefix remaining')
scan = [0 <= prefix, 0 <= remaining, prefix+remaining == n, n <= limit,
        0 <= hist[digit], hist[digit] <= remaining]
scanned = Store(hist, digit, prefix)
end = prefix+hist[digit]
prove('exclusive prefix step', ranges+scan, And(
    scanned[digit] == prefix, end <= n, end+(remaining-hist[digit]) == n,
    Implies(watched != digit, scanned[watched] == hist[watched])))

# At scatter time each bucket owns [start,start+freq). Its cursor equals
# start plus the number of occurrences already consumed in the source prefix.
written = Array('written', IntSort(), IntSort())
after = Store(written, digit, written[digit]+1)
cursor = [0 <= start, 0 <= freq, start+freq <= n, n <= limit,
          0 <= written[watched], written[watched] <= freq,
          Implies(digit == watched, written[watched] < freq),
          hist[watched] == start+written[watched]]
prove('scatter preserves cursor', ranges+cursor, And(
    updated[watched] == start+after[watched], after[watched] <= freq,
    Implies(digit == watched, And(start <= hist[digit], hist[digit] < start+freq,
                                  hist[digit]*8+7 < 2**63))))
# For any destination index in this bucket, crossing it consumes exactly
# that slot. Starting with no slots and ending at freq covers the interval.
slot = Int('slot')
prove('scatter covers each slot once', ranges+cursor+[start <= slot, slot < start+freq],
      increment(slot < updated[watched]) == increment(slot < hist[watched]) +
      increment(And(digit == watched, hist[digit] == slot)))
prove('scatter covers full interval', cursor+[start <= slot, slot < start+freq],
      And(Implies(written[watched] == 0, slot >= hist[watched]),
          Implies(written[watched] == freq, slot < hist[watched])))
prove('different buckets cannot collide', [0 <= used, used < freq, start+freq <= next_start,
      0 <= pos], start+used < next_start+pos)
prove('same bucket preserves input order', [0 <= used, 0 <= i], start+used < start+used+1+i)
prove('stale cursor loses a slot', ranges+cursor+[digit == watched],
      hist[watched] == start+after[watched], sat)

# The unrolled group and its scalar remainder cover the original length.
# Division here is mathematical. The machine setup that computes the
# remainder via reciprocal multiplication is outside these obligations.
for width in (3, 5, 6, 8):
    remainder = n % width
    bulk = n-remainder
    prove(f'group of {width} bounds and progress', [0 <= n, n <= limit, 0 <= i,
          i % width == 0, i < bulk], And(i+width <= bulk, bulk <= n,
          (i+width)*8 < 2**63, bulk-i-width < bulk-i))
    prove(f'group of {width} tail', [0 <= n, n <= limit],
          And(bulk >= 0, bulk % width == 0, bulk+remainder == n,
              0 <= remainder, remainder < width))
