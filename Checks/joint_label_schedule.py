# SPDX-License-Identifier: 0BSD
"""Independent synthetic shortest-path oracle on cyclic paired counts."""
from collections import deque
from itertools import permutations

def require(condition):
    if not condition:
        raise ValueError("synthetic schedule control failed")

def tables(n):
    for a in range(n+1):
        for b in range(n-a+1):
            for c in range(n-a-b+1):
                yield (a,b,c,n-a-b-c)

def step(s,i,t):
    q=list(s)
    q[i]-=t
    q[(i+1)%4]+=t
    return tuple(q)

def distances(s):
    d={s:0}
    todo=deque([s])
    while todo:
        q=todo.popleft()
        for i in range(4):
            for t in (-1,1):
                r=step(q,i,t)
                if min(r)>=0 and r not in d:
                    d[r]=d[q]+1
                    todo.append(r)
    return d

def schedule(s,target,f,order):
    q=s
    for i in order:
        q=step(q,i,f[i])
        if min(q)<0:
            return False
    return q==target

pairs=zero_choices=unit_moves=0
for n in range(9):
    states=list(tables(n))
    for s in states:
        d=distances(s)
        require(len(d)==len(states))
        for t in states:
            x=[u-v for u,v in zip(s,t)]
            v=(x[0],x[0]+x[1],x[0]+x[1]+x[2],0)
            w=sorted(v)
            best=w[2]+w[3]-w[0]-w[1]
            require(d[t]==best)
            pairs+=1
            f=tuple(z-w[1] for z in v)
            require(sum(map(abs,f))==best)
            for k in range(4):
                if f[k]!=0:
                    continue
                zero_choices+=1
                valid=next((o for o in permutations(i for i in range(4) if i!=k) if schedule(s,t,f,o)),None)
                require(valid is not None)
                q=s
                for i in valid:
                    sign=1 if f[i]>=0 else -1
                    for _ in range(abs(f[i])):
                        q=step(q,i,sign)
                        require(min(q)>=0)
                        unit_moves+=1
                require(q==t)
# A balanced flow in the wrong execution order is infeasible.
require(not schedule((1,0,0,0),(0,0,1,0),(1,1,0,0),(1,0)))
print(f"Joint safe schedule: {pairs} shortest-path pairs, {zero_choices} zero-edge choices, {unit_moves} explicit unit transfers")
