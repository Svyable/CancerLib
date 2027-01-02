#!/usr/bin/env python3
# SPDX-License-Identifier: 0BSD
"""Independent control for containment. Exact rational arithmetic, in units of log 2.

Resistant cells start at 1 and double n times up to K = 2^n. The growth rate g is constant on each
size class (2^(i-1), 2^i], so a treated course that keeps the total in class c(i) during the i-th
doubling takes exactly sum 1/g(c(i)) units. Does not use Lean.
"""
from fractions import Fraction as F
from itertools import product
import random
random.seed(7)

def rates(n, rising=False):
    g = sorted((F(random.randint(1, 30), random.randint(1, 9)) for _ in range(n)), reverse=not rising)
    return [None] + g            # g[1] .. g[n], class i is (2^(i-1), 2^i]

def length(g, c): return sum(1 / g[i] for i in c)
def hold(g, n, low): return sum(1 / g[max(low, i)] for i in range(1, n + 1))

cases = courses = 0
for _ in range(120):
    n = random.randint(1, 5); g = rates(n)
    for low in range(1, n + 1):
        L = [length(g, c) for c in product(*[range(max(low, i), n + 1) for i in range(1, n + 1)])]
        assert max(L) == n / g[n] == hold(g, n, n)
        assert min(L) == hold(g, n, low)
        cases += 1; courses += len(L)
# the split: resistant cells reach the held size, then grow alone
for _ in range(200):
    n = random.randint(2, 6); g = rates(n); low = random.randint(1, n)
    assert hold(g, n, low) == F(low) / g[low] + sum(1 / g[i] for i in range(low + 1, n + 1))
# dropped premise: if crowding speeds resistant cells up, holding at the limit is the worst course
worse = 0
for _ in range(200):
    n = random.randint(2, 5); g = rates(n, rising=True)
    L = [length(g, c) for c in product(*[range(i, n + 1) for i in range(1, n + 1)])]
    assert min(L) == n / g[n]; worse += max(L) > n / g[n]
# constant rate: nothing to gain
for _ in range(50):
    n = random.randint(1, 5); r = F(random.randint(1, 9), random.randint(1, 9)); g = [None] + [r] * n
    assert hold(g, n, 1) == hold(g, n, n) == n / r
assert worse > 150
print(f"PASS: {courses} treated courses in {cases} settings, longest and shortest decided exactly; "
      f"holding at the limit was worst in all 200 cases with the opposite sign, strictly in {worse}")
