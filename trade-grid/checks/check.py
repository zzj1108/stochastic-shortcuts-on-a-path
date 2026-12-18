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
from itertools import product
for a,b in product(range(58),repeat=2):
    if a-b==7 and b<=1:
        assert a<=8 and 6+6>a+1
for x,y in combinations(V,2):
    assert len(N[x]&N[y])<=1
print("maximum overlap 8, required 11")
hist=Counter()
for A in L[:1]:
 for B in D[A]:
    for C in D[B]:
        if A==C:continue
        for Z in D[C]:
            if Z==B:continue
            for E in D[Z]:
                if E!=C:hist[bool(A&C&E-B-Z)]+=1
print('degree 7 from first base',sorted(hist.items()))
