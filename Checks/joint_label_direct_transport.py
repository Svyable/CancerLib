# SPDX-License-Identifier: 0BSD
"""Synthetic aggregate coupling controls, no patient records."""
from functools import lru_cache

def require(condition, info):
    if not condition:
        raise ValueError(info)

def tables(n):
    for a in range(n + 1):
        for b in range(n - a + 1):
            for c in range(n - a - b + 1):
                yield (a, b, c, n-a-b-c)

def fill(s, d):
    t = min(sum(s), sum(d))
    r, c = min(s[0], t), min(d[0], t)
    z = min(r, c)
    return ((z, r-z), (c-z, t-r-c+z))

def rows(m):
    return tuple(map(sum, m))

def cols(m):
    return tuple(map(sum, zip(*m)))

def sub(a, b):
    return tuple(x-y for x, y in zip(a,b))

def plan(a,b):
    E,O = (0,2),(1,3)
    s = tuple(max(0,x-y) for x,y in zip(a,b))
    d = tuple(max(0,y-x) for x,y in zip(a,b))
    se,so = tuple(s[i] for i in E),tuple(s[i] for i in O)
    de,do = tuple(d[i] for i in E),tuple(d[i] for i in O)
    eo,oe = fill(se,do),fill(so,de)
    ee,oo = fill(sub(se,rows(eo)),sub(de,cols(oe))),fill(sub(so,rows(oe)),sub(do,cols(eo)))
    m = [[0]*4 for _ in range(4)]
    for I,J,M in ((E,O,eo),(O,E,oe),(E,E,ee),(O,O,oo)):
        for i in range(2):
            for j in range(2):
                m[I[i]][J[j]] = M[i][j]
    require(all(m[i][i] == 0 for i in range(4)), (a,b,"diagonal"))
    require(tuple(map(sum,m)) == s and tuple(map(sum,zip(*m))) == d, (a,b,"surplus"))
    for i in range(4):
        m[i][i] = min(a[i],b[i])
    require(all(x>=0 for row in m for x in row), (a,b,"negative"))
    require(tuple(map(sum,m)) == a and tuple(map(sum,zip(*m))) == b, (a,b,"margins"))
    return m

def bits(i,j):
    return 0 if i==j else (2 if (i+j)%2==0 else 1)

def oracle(a,b):
    labels = tuple(i for i,c in enumerate(a) for _ in range(c))
    n = len(labels)
    @lru_cache(None)
    def go(k, t):
        if k==n:
            return (0,0,0)
        opt = [10**9]*3
        i = labels[k]
        for j,count in enumerate(t):
            if count:
                tt = list(t)
                tt[j] -= 1
                c,v,w = go(k+1,tuple(tt))
                change = int(i!=j)
                delta = bits(i,j)
                opt[0] = min(opt[0],c+change)
                opt[1] = min(opt[1],v+delta)
                opt[2] = min(opt[2],w+change*(2*n+1)+delta)
        return tuple(opt)
    return go(0,b)

count = exhaustive = strict = 0
for n in range(9):
    for a in tables(n):
        for b in tables(n):
            p = plan(a,b)
            ch = sum(p[i][j] for i in range(4) for j in range(4) if i!=j)
            bt = sum(p[i][j]*bits(i,j) for i in range(4) for j in range(4))
            delta = [x-y for x,y in zip(a,b)]
            expect_ch = sum(max(0,d) for d in delta)
            expect_bt = max(abs(delta[0])+abs(delta[2]),abs(delta[1])+abs(delta[3]))
            require((ch,bt)==(expect_ch,expect_bt),(a,b,"cost"))
            count += 1
            strict += int(bt>ch)
            if n<=5:
                require(oracle(a,b)==(ch,bt,ch*(2*n+1)+bt),(a,b,"oracle"))
                exhaustive += 1
require((count,exhaustive,strict)==(53559,4878,30624),"coverage")
print(f"Direct paired-label transport: {count} synthetic pairs, {exhaustive} independent exhaustive optima, {strict} strict cost gaps")
