#!/usr/bin/env python3
# SPDX-License-Identifier: 0BSD
"""Exact control for Bridges/BadScan.lean (standard library only).

It does not use the theorem. A decoder looks at the scans, tries every way in which up to `k` of them
may be bad, and collects all growth rates of lines that pass through the other scans' error bars. It
answers with the middle. Its error is compared with 2 * eps / L, where L is the shortest time that
m + 1 scans in a row take (n = 2 * k + m + 1), on random scans and on the worst ones. A least-squares
line is run on the same scans. Random cases are a test, not a proof.
"""
from fractions import Fraction as F
from itertools import combinations
import random


class OutOfDomain(ValueError):
    pass


def best_error(t, eps, k):
    """2 * eps / L, or None when there is no guarantee."""
    n = len(t)
    if isinstance(eps, float) or any(isinstance(s, float) for s in t):
        raise OutOfDomain("use exact numbers")
    if eps < 0 or k < 0 or any(s >= u for s, u in zip(t, t[1:])):
        raise OutOfDomain("scan days must increase, and eps and k must not be negative")
    m = n - 1 - 2 * k
    if m < 1:
        return None
    return F(2 * eps) / min(t[i + m] - t[i] for i in range(n - m))


def rates(t, y, eps, k):
    """The lowest and the highest growth rate that the scans allow, None for no limit."""
    low, high, some = None, None, False
    for bad in combinations(range(len(t)), min(k, len(t))):
        kept = [i for i in range(len(t)) if i not in bad]
        pairs = [(i, j) for i, j in combinations(kept, 2)]
        if not pairs:
            return None
        lo = max((y[j] - y[i] - 2 * eps) / F(t[j] - t[i]) for i, j in pairs)
        hi = min((y[j] - y[i] + 2 * eps) / F(t[j] - t[i]) for i, j in pairs)
        if lo <= hi:
            low = lo if not some else min(low, lo)
            high = hi if not some else max(high, hi)
            some = True
    assert some, "the scans fit no state"
    return low, high


def slope(t, y):
    mid = F(sum(t), len(t))
    return sum((s - mid) * v for s, v in zip(t, y)) / sum((s - mid) ** 2 for s in t)


def main():
    rng = random.Random(5)
    attained = worse = 0
    for _ in range(1200):
        k = rng.randint(0, 2)
        n = rng.randint(2 * k + 2, 2 * k + 4)
        t = [F(d) for d in sorted(rng.sample(range(0, 400, 5), n))]
        eps = F(rng.randint(1, 9), rng.randint(10, 40))
        best = best_error(t, eps, k)
        # random scans, some of them bad
        v, g = F(rng.randint(-5, 5)), F(rng.randint(-9, 9), 100)
        y = [v + g * s + eps * F(rng.randint(-8, 8), 8) for s in t]
        for i in rng.sample(range(n), rng.randint(0, k)):
            y[i] += rng.choice((-1, 1)) * F(rng.randint(1, 400), 50)
        low, high = rates(t, y, eps, k)
        assert abs((low + high) / 2 - g) <= best
        # the worst scans: two lesions, one stable and one growing, agree on m + 1 scans in a row
        m = n - 1 - 2 * k
        i0 = min(range(n - m), key=lambda i: t[i + m] - t[i])
        h = 4 * eps / (t[i0 + m] - t[i0])
        line = [-2 * eps + h * (s - t[i0]) for s in t]
        outside = [i for i in range(n) if not i0 <= i <= i0 + m]
        first = set(outside[:k])
        y = [0 if i in first else line[i] if i in outside else line[i] / 2 for i in range(n)]
        assert sum(abs(a - b) > eps for a, b in zip(y, line)) <= k
        assert sum(abs(a) > eps for a in y) <= k
        low, high = rates(t, y, eps, k)
        assert low <= 0 and high >= h and max(-low, high) >= h
        assert max(abs((low + high) / 2), abs((low + high) / 2 - h)) == best
        attained += 1
        # one bad scan moves a fitted line as far as it likes
        if k:
            y = [F(0)] * n
            y[-1] = 1000 * eps * n
            worse += abs(slope(t, y)) > best
    print(f"{attained} random series agree with the formula, and the worst scans attain it")
    print(f"one bad scan pushed a fitted line past the best error in {worse} series")
    # evenly spaced scans: one bad scan costs two visits
    for n in range(4, 12):
        days = [F(90 * i) for i in range(n)]
        assert best_error(days, F(1, 5), 1) == best_error(days[:-2], F(1, 5), 0)
    # with 2 * k + 1 scans the rates have no limit, or the decoder cannot choose
    assert best_error([0, 90, 180], F(1, 5), 1) is None
    wide = [rates([0, 90, 180], [0, F(c), 0], F(1, 5), 1) for c in (10, 1000)]
    assert wide[1][1] - wide[1][0] > 50 * (wide[0][1] - wide[0][0])
    refused = 0
    for bad in (([0, 90], 0.2, 0), ([0.0, 90], F(1, 5), 0), ([90, 0], F(1, 5), 0), ([0, 0], F(1, 5), 0),
                ([0, 90], F(-1, 5), 0), ([0, 90], F(1, 5), -1)):
        try:
            best_error(*bad)
        except OutOfDomain:
            refused += 1
    assert refused == 6
    print(f"{refused} inputs outside the hypotheses are refused")


if __name__ == "__main__":
    main()
