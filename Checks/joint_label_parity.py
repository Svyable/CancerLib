# SPDX-License-Identifier: 0BSD
"""Exact synthetic control: enumerate all meaningful signed circulations."""
def tables(n):
    for a in range(n+1):
        for b in range(n-a+1):
            for c in range(n-a-b+1):
                yield (a,b,c,n-a-b-c)

pairs=checks=0
for n in range(9):
    rows=list(tables(n))
    for x in rows:
        for y in rows:
            d=[a-b for a,b in zip(x,y)]
            v=(d[0],d[0]+d[1],d[0]+d[1]+d[2],0)
            parity=max(abs(d[0])+abs(d[2]),abs(d[1])+abs(d[3]))
            best=min(sum(abs(z+t) for z in v) for t in range(-n,n+1))
            if best!=parity:
                raise ValueError((x,y,best,parity))
            pairs+=1
            checks+=2*n+1
print(f"Opposite-cell parity budget: {pairs} pairs, {checks} exact circulation checks")
