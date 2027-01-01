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


def fixed():
    # Enumerate ordered rows without the endpoint formulas.
    tables = {(0,0,0): {Fraction(0)}}
    checked = 0
    for k in range(1,7):
        new = {}
        for (l,h,m),xs in tables.items():
            for a,b,c in product(range(1,8-l),range(6-h),range(6-m)):
                if b+c:
                    new.setdefault((l+a,h+b,m+c),set()).update(
                        x+Fraction(a*b,b+c) for x in xs)
        tables = new
        for l,h,m in product(range(1,8),range(6),range(6)):
            xs = tables.get((l,h,m))
            require(bool(xs)==(k<=min(l,h+m)), (k,l,h,m))
            if not xs or not h or not m or k==1:
                continue
            C = h+m+1-k
            require(min(xs)==max(Fraction(h,C),k-m), (k,l,h,m,'min'))
            require(max(xs)==l-max(Fraction(m,C),k-h), (k,l,h,m,'max'))
            checked += 1
        if k==1:
            require(min(tables[2,1,1])>Fraction(1,2),'one row')
        if k==2:
            require(min(tables[3,2,0])>2,'no misses')
    require(checked>0, 'coverage')
    print('Fixed k margins',checked)


if __name__ == '__main__':
    fixed()
