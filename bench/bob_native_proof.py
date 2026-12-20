"""Independent arithmetic obligations for the ARM64 slice and sorting runtime."""
from z3 import And, LShR, BitVecs, Concat, Extract, Ints, Not, Or, Solver, ULT, ULE, sat, unsat


def prove(name, hypotheses, conclusion, expected=unsat):
    solver = Solver()
    solver.set(timeout=10000)
    solver.add(*hypotheses, Not(conclusion))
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
