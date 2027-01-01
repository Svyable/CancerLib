# SPDX-License-Identifier: 0BSD
"""Synthetic conservation-ledger oracle; no biological measurements."""
def tables(n):
    for a in range(n+1):
        for b in range(n-a+1):
            for c in range(n-a-b+1):
                yield (a,b,c,n-a-b-c)
checks=shifts=ties=0
for n in range(10):
    rows=list(tables(n))
    for a in rows:
        for b in rows:
            d=[i-j for i,j in zip(a,b)]
            v=[d[0],d[0]+d[1],sum(d[:3]),0]
            ordered=sorted(v)
            expected=ordered[2]+ordered[3]-ordered[0]-ordered[1]
            optimum=min(sum(abs(t+x) for x in v) for t in range(-n,n+1))
            if optimum!=expected:
                raise SystemExit(("minimum",a,b))
            for t in range(-n,n+1):
                flow=[t+x for x in v]
                balances=[flow[i]-flow[(i-1)%4] for i in range(4)]
                cost=sum(abs(x) for x in flow)
                if balances!=d or (cost==expected)!=(-ordered[2]<=t<=-ordered[1]):
                    raise SystemExit(("shift",a,b,t))
                shifts+=1
            checks+=1
            ties+=ordered[2]>ordered[1]
print(f"Joint signed ledger: {checks} table pairs, {shifts} circulation checks, {ties} nonunique optimum intervals")
