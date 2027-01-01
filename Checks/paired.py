# SPDX-License-Identifier: 0BSD
from itertools import product

def require(ok, case):
    if not ok:
        raise ValueError(case)

def run():
    margins = audits = agreements = 0
    for n in range(13):
        cells = {}
        for h in range(n+1):
            for m in range(n-h+1):
                for f in range(n-h-m+1):
                    z = n-h-m-f
                    cells.setdefault((h+m,h+f), []).append((m,h,z))
        for r,p in product(range(n+2), repeat=2):
            rows = cells.get((r,p),[])
            for g in range(n+2):
                require(any(h+z == g for m,h,z in rows) ==
                        any(g+p+2*m == n+r for m,h,z in rows), (n,r,p,g))
                agreements += 1
            for m in range(n+2):
                hits = [h for x,h,z in rows if x == m]
                require(bool(hits) == (r<=n and p<=n and r-p<=m<=min(r,n-p)),
                        (n,r,p,m))
                margins += 1
                for a,d in product(range(r+2), repeat=2):
                    feasible = any(h>=a and m>=d for h in hits)
                    bound = (r<=n and p<=n and a+d<=r and a<=p and
                             max(d,r-p)<=m<=min(r-a,n-p))
                    require(feasible == bound, (n,r,p,m,a,d))
                    audits += 1
    require((margins,audits,agreements)==(11024,728689,11024),'coverage')
    for r in range(13):
        for h,d in product(range(r+2), repeat=2):
            actual = {d+j for j in range(r-h-d+1)}
            bound = {m for m in range(r+2) if d<=m and m+h<=r}
            require(actual == bound, (r,h,d))
    print(margins,audits,agreements)

if __name__ == '__main__':
    run()
