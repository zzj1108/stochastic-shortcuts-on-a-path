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
def saturated():
    for C in L:
        for x in sorted(C):
            T=[B for B in D[C] if x not in B]
            assert len(T)==7
            yield C,x,T
def arms(C,x,B):
    return [A for A in D[B] if A!=C and x in A]
def pick(C,J,A):
    z,=(J-C)&A
    return z
def mark(C,y,A):
    u,=(N[y]&C)-A
    return u
def pairs():
    for C,x,T in saturated():
        for B,E in combinations(T,2):
            for A in arms(C,x,B):
                for F in arms(C,x,E):
                    yield C,x,T,B,E,A,F
def inv(C,x,T,B,A,p):
    return next(iter({next(iter(J&B&N[x])) for J in T if J!=B and p in N[pick(C,J,A)]}))
count=0
for C,x,T in saturated():
    B,E,H=next((B,E,H) for B,E,H in combinations(T,3) if not B&E&H&N[x])
    p,=B&E&N[x];j,=E&H&N[x];q,=B&H&N[x]
    v,=E&N[x]-B-H
    for A in arms(C,x,B):
        for K in arms(C,x,H):
            y=inv(C,x,T,B,A,p);k=inv(C,x,T,H,K,j)
            if y==k or not any({v,y,k}<=J for J in T):continue
            assert any({v,inv(C,x,T,B,A,q),inv(C,x,T,H,K,q)}<=J for J in T)
            count+=1
print(count,"nontrivial transverse tests, order two may be degenerate")
assert all(len(T)==7 for C,x,T in saturated())
