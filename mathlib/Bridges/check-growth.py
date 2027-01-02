#!/usr/bin/env python3
# SPDX-License-Identifier: 0BSD
"""Exact control for GrowthScans.lean (standard library only).

A lesion's log-volume on day t is v + g * t, and every scan reads it within `eps`. `bruteforce`
intersects the strips that the scans leave for the difference between two lesions and takes the
largest value of the wanted quantity at the corners. `growth_error` and `forecast_error` are the
formulas of the file and refuse input outside its hypotheses. Log-volumes are exact fractions here;
only the doubling example uses volumes, and it compares whole powers. Random cases are a test, not
a proof.
"""
from fractions import Fraction as F
from itertools import combinations, product
import random


class OutOfDomain(ValueError):
    pass


def number(t):
    return isinstance(t, (int, F)) and not isinstance(t, bool)


def check(days, eps):
    if not all(map(number, days)) or not number(eps):
        raise OutOfDomain("days and the error bound must be exact numbers")
    if eps < 0:
        raise OutOfDomain("the error bound must not be negative")
    if len(days) < 2 or min(days) == max(days):
        raise OutOfDomain("two scans on different days are needed")


def growth_error(days, eps):
    check(days, eps)
    return F(2 * eps) / (max(days) - min(days))


def forecast_error(days, eps, day):
    check(days, eps)
    if not number(day) or day < max(days):
        raise OutOfDomain("a forecast is for a day after the last scan")
    return eps * (1 + F(2 * (day - max(days))) / (max(days) - min(days)))


def bruteforce(days, eps, target):
    """Half the largest `target` on differences `(v, g)` that no scan can see."""
    corners = []
    for s, t in combinations(sorted(set(days)), 2):
        for p, q in product((-2 * eps, 2 * eps), repeat=2):
            g = F(q - p) / (t - s)
            v = p - g * s
            if all(abs(v + g * day) <= 2 * eps for day in days):
                corners.append((v, g))
    return max(target[0] * v + target[1] * g for v, g in corners) / 2


def same_scans_possible(days, eps, g):
    """Can growth at rate `g` and no growth give the same scans? Checked on the level in between."""
    levels = [g * day for day in days]
    return max(levels) - min(levels) <= 4 * eps


def main():
    rng = random.Random(7)
    for _ in range(4000):
        days = [rng.randint(0, 400) for _ in range(rng.randint(2, 7))]
        eps = F(rng.randint(0, 12), rng.randint(1, 12))
        if min(days) == max(days):
            continue
        day = max(days) + rng.randint(0, 300)
        assert growth_error(days, eps) == bruteforce(days, eps, (0, 1))
        assert forecast_error(days, eps, day) == bruteforce(days, eps, (1, day))
        # The line through the first and the last scan attains both, under the worst errors.
        span = max(days) - min(days)
        slopes = [F(q - p) / span for p, q in product((-eps, eps), repeat=2)]
        assert max(map(abs, slopes)) == growth_error(days, eps)
        ahead = [q + F(q - p) / span * (day - max(days)) for p, q in product((-eps, eps), repeat=2)]
        assert max(map(abs, ahead)) == forecast_error(days, eps, day)
        # Growth that is invisible: explicit errors that make the two records equal.
        g = F(4 * eps) / span * F(rng.choice((9, 10, 11)), 10)
        hidden = same_scans_possible(days, eps, g)
        assert hidden == (g * span <= 4 * eps)
        if hidden:
            middle = g * F(min(days) + max(days), 2)
            assert all(abs(g * day - middle) / 2 <= eps for day in days)
    print("4000 random series agree with the formulas, and the first and last scan attain them")

    # Volumes within a quarter, doubling time 400 days: 2^(500/400) <= (5/4)^4 < 2^(520/400).
    assert F(2) ** 5 <= F(5, 4) ** 16 and F(5, 4) ** 40 < F(2) ** 13
    print("a doubling time of 400 days can stay hidden for 500 days but not for 520")

    bad = [([0, 90], F(-1)), ([0, 90], 0.1), ([30], F(1)), ([30, 30], F(1)), ([0, True], F(1))]
    for days, eps in bad:
        try:
            growth_error(days, eps)
        except OutOfDomain:
            continue
        raise AssertionError((days, eps))
    try:
        forecast_error([0, 90], F(1), 60)
    except OutOfDomain:
        pass
    else:
        raise AssertionError("a day before the last scan was accepted")
    print("6 inputs outside the hypotheses are refused")


if __name__ == "__main__":
    main()
