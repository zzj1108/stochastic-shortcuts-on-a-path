"""Enumerate maximum cocliques and canonical resolutions, using only adjacency."""
from itertools import combinations
from collections import Counter

def models():
    V=range(5)
    yield 2,V,{(a,b) for a,b in combinations(V,2) if (b-a)%5 in (1,4)}
    V=range(10)
    L=list(combinations(range(5),2))
    yield 3,V,{(a,b) for a,b in combinations(V,2) if not set(L[a])&set(L[b])}
    V=range(50)
    def adj(a,b):
        i,j=divmod(a,5)
        k,l=divmod(b,5)
        if k<5:return i==k and (l-j)%5 in (1,4)
        if i>=5:return i==k and (l-j)%5 in (2,3)
        return (i*k+j-l)%5==0
    yield 7,V,{(a,b) for a,b in combinations(V,2) if adj(a,b)}
def neighborhoods(k,V,E):
    N={x:{y for u,y in E if u==x}|{y for y,v in E if v==x} for x in V}
    assert all(len(N[x])==k for x in V)
    assert all(len(N[x]&N[y])+(y in N[x])==1 for x,y in combinations(V,2))
    return N



def independent_sets(V, N, size):
    excluded = {v:sum(1<<x for x in N[v]) for v in V}
    def recurse(available, left, chosen):
        if left == 0:
            yield frozenset(chosen)
            return
        while available.bit_count() >= left:
            b = available & -available
            available ^= b
            x = b.bit_length()-1
            yield from recurse(available & ~excluded[x], left-1, chosen+[x])
    yield from recurse(sum(1<<x for x in V), size, [])

k,V,E=list(models())[-1]
N=neighborhoods(k,V,E)
L=list(independent_sets(V,N,15))
assert len(L)==100
def d(S,T):return len(T-S)
D={S:[T for T in L if d(S,T)==7] for S in L}
assert all(len(x)==15 for x in D.values())
profiles=[(0,57,0,57),(57,105,1,49),(105,147,1,43),(147,180,3,36),(180,207,4,31)]
def steps(n):
    for c in range(58):
        for p in range(58-c):
            w=8*(57-c-p)
            if w+c==n and all(16*k*c<=c*(c-1)+k*(k+1)*(57-p) for k in range(9)):
                yield (n,w+p,c,p)
seen=[profiles[0]]
while True:
    a,b,c,p=seen[-1]
    candidates=[r for r in steps(b) if r[2]+p<=58]
    print('after',b,'choices',candidates)
    if not candidates:break
    assert len(candidates)==1 and len(seen)<6
    seen.extend(candidates)
assert seen==profiles
print('degree 7 example of a reduced closed walk')
for S in L:
    A,B=D[S][:2]
    C=next(z for z in D[A] if z!=S and z in D[B])
    print([L.index(z) for z in (S,A,C,B,S)])
    break
