#!/usr/bin/env python3
# SPDX-License-Identifier: 0BSD
"""Exact independent count and published-aggregate model controls.

No patient data. Historical fixtures: Orden's MIT-licensed
trial-design-tables-lean, aef2b2e59811218eeae72012dcd6ee9e400bcad8.
No donor code imported. This tests the mathematical model, not clinical use.
"""
from fractions import Fraction
from math import comb


def require(condition):
    if not condition:
        raise RuntimeError("two-stage control failed")


def direct_row(n, a, b):
    return [comb(n, k) * a**k * b**(n-k) for k in range(n+1)]


def recurrence_row(n, a, b):
    row = [1]
    for _ in range(n):
        nxt = [0] * (len(row)+1)
        for k, weight in enumerate(row):
            nxt[k] += b * weight
            nxt[k+1] += a * weight
        row = nxt
    return row


def evaluate(d, a, b, row):
    n, m, f, e, r = d
    w, z = row(n, a, b), row(m, a, b)
    cont = sum(w[x] for x in range(n+1) if f < x < e)
    reject = sum(w[x] * z[y]
                 for x in range(n+1) for y in range(m+1)
                 if f < x and (e <= x or (x < e and r <= x+y)))
    return Fraction(reject, (a+b)**(n+m)), Fraction(
        n*(a+b)**n + m*cont, (a+b)**n)


def sequence_oracle(d, a, b):
    n, m, f, e, r = d
    reject, observations = 0, 0
    for mask in range(1 << (n+m)):
        x = (mask & ((1 << n)-1)).bit_count()
        y = (mask >> n).bit_count()
        weight = a**(x+y) * b**(n+m-x-y)
        if f < x and (e <= x or (x < e and r <= x+y)):
            reject += weight
        observations += weight * (n+m if f < x < e else n)
    den = (a+b)**(n+m)
    return Fraction(reject, den), Fraction(observations, den)


def main():
    count = 0
    for n in range(1, 5):
        for m in range(1, 5):
            if n+m > 7:
                continue
            for f in range(n+1):
                for e in range(f+1, n+2):
                    for r in range(n+m+2):
                        d = (n, m, f, e, r)
                        strict = (n, m, f, e+1, r+1)
                        for a, b in [(0,1), (1,0), (1,1), (2,3), (3,7)]:
                            x = evaluate(d, a, b, recurrence_row)
                            require(x == evaluate(d, a, b, direct_row))
                            require(x == sequence_oracle(d, a, b))
                            require(evaluate(strict, a, b, direct_row)[0] <= x[0])
                            require(n <= x[1] <= n+m)
                            count += 1
    require(count == 4410)
    fixtures = [
        ((18,24,6,11,18), (15,31,5,12,19), Fraction(4,5),
         Fraction(383336658484072353,15625000000000000),
         Fraction(5906723483552001,250000000000000)),
        ((25,31,8,14,23), (24,39,8,15,25), Fraction(9,10),
         Fraction(69658829013425447675441759,2000000000000000000000000),
         Fraction(8671300144306396664873721,250000000000000000000000)),
    ]
    for base, alt, target, en_base, en_alt in fixtures:
        for d in [base, alt]:
            require(evaluate(d, 3, 7, direct_row)[0] <= Fraction(1,20))
            require(evaluate(d, 1, 1, direct_row)[0] >= target)
            require(evaluate(d, 3, 7, direct_row) == evaluate(d, 3, 7, recurrence_row))
        require(evaluate(base, 3, 7, direct_row)[1] == en_base)
        require(evaluate(alt, 3, 7, direct_row)[1] == en_alt < en_base)
        n, m, f, e, r = base
        require(evaluate((n,m,f,e+1,r+1), 1, 1, direct_row)[0] < target)
        require(alt[0]+alt[1] > n+m)
    print(f"two-stage audit: {count} synthetic model controls; 2 aggregate row comparisons")


if __name__ == "__main__":
    main()
