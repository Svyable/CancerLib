# SPDX-License-Identifier: 0BSD
"""Explicit row allocations vs the two-stratum sharp endpoints."""
from fractions import Fraction
from itertools import product


def require(ok, case):
    if not ok:
        raise ValueError(case)


def run():
    cases = allocations = 0
    for L,H,M in product(range(2,8), range(1,7), range(1,7)):
        cap = H+M-1
        values = []
        for l,h,m in product(range(1,L),range(H+1),range(M+1)):
            if not 0 < h+m < H+M:
                continue
            x = Fraction(l*h,h+m) + Fraction((L-l)*(H-h), H+M-h-m)
            values.append(x)
            allocations += 1
        require(len(values)==(L-1)*((H+1)*(M+1)-2), (L,H,M))
        require(cap*min(values)==H and cap*(L-max(values))==M, (L,H,M))
        cases += 1
    require(cases==216, cases)
    # One hypothetical row, one A miss and a single B hit defeats cap zero.
    require(1 > (1-1)*1, 'single row')
    print('Stratified margins and allocations',cases,allocations)


if __name__ == '__main__':
    run()
