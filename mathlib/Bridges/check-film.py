# SPDX-License-Identifier: 0BSD
"""Exact check of the dose-check criterion, without Lean.

Film response rises by between m and M per gray. Strips get doses s_i and are read within eps, the
plan's film is read within eps, and up to k strips are spoiled. A check has to pass every dose
within a of the plan p and fail every dose more than b from it.

Such a check fails to exist exactly when a dose x that must pass and a dose x' that must fail can
give the same readings: two responses f, g and sets A, B of at most k spoiled strips with
|f(s_i) - g(s_i)| <= 2 eps for the other strips and |f(x) - g(x')| <= 2 eps. For given x, x', A, B
that is a system of difference constraints, decided here by shortest paths over exact fractions.
Nothing in the decision uses the formula under test.
"""
from fractions import Fraction as F
from itertools import combinations
from math import ceil
import random
import sys


def feasible(s, keep, x, x2, m, M, eps):
    """Are there responses f, g (slopes in [m, M]) that agree within 2 eps where they must?"""
    # variables: f at s and x, g at s and x2; u - v <= w is the edge v -> u of length w
    pf, pg = list(s) + [x], list(s) + [x2]
    n = len(s) + 1
    big = None
    dist = [[big] * (2 * n) for _ in range(2 * n)]
    for i in range(2 * n):
        dist[i][i] = F(0)

    def le(u, v, w):  # u - v <= w
        if dist[v][u] is None or w < dist[v][u]:
            dist[v][u] = w

    for off, pts in ((0, pf), (n, pg)):
        for i in range(n):
            for j in range(n):
                if pts[i] <= pts[j] and i != j:
                    le(off + j, off + i, M * (pts[j] - pts[i]))
                    le(off + i, off + j, -m * (pts[j] - pts[i]))
    for i in list(keep) + [n - 1]:
        le(i, n + i, 2 * eps)
        le(n + i, i, 2 * eps)
    for h in range(2 * n):
        dh = dist[h]
        for i in range(2 * n):
            a = dist[i][h]
            if a is None:
                continue
            di = dist[i]
            for j in range(2 * n):
                if dh[j] is not None and (di[j] is None or a + dh[j] < di[j]):
                    di[j] = a + dh[j]
        if any(dist[i][i] < 0 for i in range(2 * n)):
            return False
    return True


def confusable(s, k, p, a, b, m, M, eps, xs, xbad):
    n = len(s)
    removed = [set(c) for r in [min(2 * k, n)] for c in combinations(range(n), r)]
    for rem in removed:
        keep = [i for i in range(n) if i not in rem]
        for x in xs:
            for x2 in xbad:
                if feasible(s, keep, x, x2, m, M, eps) or feasible(s, keep, x2, x, m, M, eps):
                    return True
    return False


def near(s, q, a, b, m, M, eps):
    return sum((M - m) * abs(q - t) <= (M + m) * (b - a) / 2 - 4 * eps for t in s)


def formula(s, k, p, a, b, m, M, eps):
    h = (a + b) / 2
    return all(near(s, q, a, b, m, M, eps) >= 2 * k + 1 for q in (p - h, p + h))


def main():
    rng = random.Random(20270102)
    good = bad = ties = 0
    while good < 120 or bad < 120:
        m = F(rng.randint(1, 4))
        M = m + rng.randint(1, 6)
        a = F(rng.randint(0, 3), 10)
        b = a + F(rng.randint(1, 4), 10)
        p = b + F(rng.randint(1, 20), 10)
        eps = m * (b - a) / 4 * F(rng.randint(0, 4), 4)
        k = rng.randint(0, 1)
        r = ((M + m) * (b - a) / 2 - 4 * eps) / (M - m)
        h = (a + b) / 2
        s = []
        for q in (p - h, p + h):
            for _ in range(rng.randint(2 * k, 2 * k + 1)):
                # on the boundary of the good zone, just outside it, or inside it
                shift = rng.choice([r, r, r + F(1, 50), r / 2, F(0)])
                s.append(max(F(0), q + rng.choice([-1, 1]) * shift))
        want = formula(s, k, p, a, b, m, M, eps)
        if (want and good >= 120) or (not want and bad >= 120):
            continue
        # doses that must pass: the two ends and points inside; doses that must fail: just beyond b
        tiny = F(1, 10 ** 6)
        xs = [p - a, p + a] + ([p] if a else [])
        xbad = [p - b - tiny, p + b + tiny] + [x for t in s for x in (t,) if abs(x - p) > b]
        got = not confusable(s, k, p, a, b, m, M, eps, xs, xbad)
        if got != want:
            sys.exit(f"mismatch: s={s} k={k} p={p} a={a} b={b} m={m} M={M} eps={eps} {got} {want}")
        good, bad = good + want, bad + (not want)
        ties += any((M - m) * abs(q - t) == (M + m) * (b - a) / 2 - 4 * eps
                    for q in (p - h, p + h) for t in s)

    # the worked example
    ex = dict(p=F(2), a=F(1, 10), b=F(3, 10), m=F(4), M=F(10), eps=F(1, 10))
    tiny = F(1, 10 ** 6)
    ends = ([F(19, 10), F(21, 10)], [F(17, 10) - tiny, F(23, 10) + tiny])
    assert not confusable([F(18, 10), F(22, 10)], 0, *ex.values(), *ends)
    assert confusable([F(2)], 0, *ex.values(), *ends)
    assert confusable([F(18, 10)] * 5, 0, *ex.values(), *ends)
    six = [F(18, 10)] * 3 + [F(22, 10)] * 3
    assert not confusable(six, 1, *ex.values(), *ends)
    assert confusable(six[:5], 1, *ex.values(), *ends)
    C = F(1, 10)
    count = ceil((8 - 2 * C) * (10 - 4) / (2 * (14 * C - 2 * F(2, 10))))
    assert count == 24, count
    print(f"ok: {good} good and {bad} bad sets of strips decided exactly, {ties} of them at a tie; "
          "2 strips for the check, 6 with one spoiled, 24 for any dose")


if __name__ == "__main__":
    main()
