# SPDX-License-Identifier: 0BSD
"""Exact synthetic table enumeration; no clinical or record-level inputs."""
from itertools import product
from collections import defaultdict

def require(p):
    if not p:
        raise RuntimeError("inconsistent three-label witness")

def compositions(n,k):
    if k == 1:
        yield (n,)
    else:
        for i in range(n+1):
            for rest in compositions(n-i,k-1):
                yield (i,) + rest

def margins(w):
    return tuple(sum(w[i] for i in range(8) if i & mask == mask)
                 for mask in (4,2,1,6,5,3))

def bounds(n,key):
    a,b,c,ab,ac,bc=key
    return max(0,ab+ac-a,ab+bc-b,ac+bc-c), min(ab,ac,bc,n+ab+ac+bc-a-b-c)

def construct(n,key,t):
    a,b,c,ab,ac,bc=key
    return (n+ab+ac+bc-a-b-c-t,c+t-ac-bc,b+t-ab-bc,bc-t,
            a+t-ab-ac,ac-t,ab-t,t)

tables=groups=ambiguous=margin_checks=invalid=0
for n in range(8):
    observed=defaultdict(set)
    for w in compositions(n,8):
        observed[margins(w)].add((w[7],w[4],n-w[0]))
        tables+=1
    groups+=len(observed)
    for key,actual in observed.items():
        a,b,c,ab,ac,bc=key
        lo,hi=bounds(n,key)
        if lo<hi:
            ambiguous+=1
        expected=set()
        for t in range(lo,hi+1):
            w=construct(n,key,t)
            require(min(w)>=0 and sum(w)==n and margins(w)==key)
            expected.add((t,a+t-ab-ac,a+b+c-ab-ac-bc+t))
        require(actual==expected)
    if n<=6:
        for key in product(range(n+1),repeat=6):
            lo,hi=bounds(n,key)
            require((lo<=hi)==(key in observed))
            margin_checks+=1
            invalid+=int(lo>hi)
print(f"Three-label margins: {tables} synthetic tables, {groups} margin groups, "
      f"{ambiguous} nontrivial intervals, {margin_checks} marginal tuples, {invalid} infeasible")
