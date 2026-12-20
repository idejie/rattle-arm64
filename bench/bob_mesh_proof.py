"""Check mathematical lemmas for the ARM64 mesh adapter, independently of code generation."""
from z3 import And, If, Ints, Not, Solver, sat, unsat


def check(name, assumptions, claim, expected=unsat):
    solver = Solver()
    solver.add(*assumptions, Not(claim))
    answer = solver.check()
    print(name, 'counterexample:', answer)
    if answer != expected:
        raise AssertionError(name)


# Each unordered non-loop pair contributes zero or one occurrence in each
# direction after rejecting duplicate directed edges. In a prefix of pairs,
# reverse_count - forward_count counts the reverse-only pairs exactly.
f, r, a, b, unmatched = Ints('forward reverse a b unmatched')
valid = [0 <= a, a <= 1, 0 <= b, b <= 1, a <= b]
invariant = [f >= 0, r >= 0, unmatched >= 0, r - f == unmatched]
check('pair induction base', [r == 0, f == 0, unmatched == 0], And(*invariant))
check('pair induction step', valid + invariant,
      (r + b) - (f + a) == unmatched + If(And(a == 0, b == 1), 1, 0))
check('balanced totals exclude unmatched reverses', invariant + [f == r], unmatched == 0)
check('dropping balance is invalid', valid, a == b, sat)
check('paired edges preserve balance', valid + [a == b, r == f], r + b == f + a)

# For a strictly increasing list containing the key, let pos be its unique
# index. Then read(mid) <= key iff mid <= pos. A missing key cannot pass
# the final equality test. The host bounds count below 2^64.
n, base, size, pos = Ints('n base size pos')
bounds = [0 < n, n < 2**64, 0 <= base, size >= 1, base + size <= n]
half = size / 2
mid = base + half
next_size = size - half
check('search base', [0 < n, n < 2**64, base == 0, size == n], And(*bounds))
check('safe midpoint and decreasing size', bounds + [size > 1],
      And(base <= mid, mid < n, 1 <= next_size, next_size < size,
          mid + next_size <= n, base + next_size <= n))
next_base = If(mid <= pos, mid, base)
window = [base <= pos, pos < base + size]
check('preserve matching index', bounds + window + [size > 1],
      And(next_base <= pos, pos < next_base + next_size))
check('final candidate', bounds + window + [size == 1], pos == base)
