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
maxima={}
for t in range(401):
 for k in range(t+1):
    if k and (t>57 or t==56):continue
    if not k: size=1+t
    elif k>=2 or t>=9:size=1+t+7*k
    else:size=1+t+399
    maxima[t]=max(maxima.get(t,0),size)
    assert size<=457 and (size<=441 or t==57)
print('overall',max(maxima.values()),'without degree 57',max(v for t,v in maxima.items() if t!=57))
print('degree seven comparison')
for C in L:
    assert len(D[C])==15 and all(len(D[B])==15 for B in D[C])
print('adjacent high degrees occur at all 100 bases in the smaller model')
