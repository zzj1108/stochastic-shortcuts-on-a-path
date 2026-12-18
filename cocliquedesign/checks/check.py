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

def examine(V, N, k, t, S, choices):
    W = set(V) - S
    B = {x:frozenset(N[x] & S) for x in W}
    F = {x:frozenset({x} | (N[x] - S)) for x in W}
    assert len(set(B.values())) == len(W)
    assert all(len(b) == t for b in B.values())
    assert all(sum({p,q} <= B[x] for x in W) == 1 for p,q in combinations(S,2))
    for x in W:
        assert len(F[x]) == k+1-t
        assert all(sum(a in B[z] for z in F[x]) == 1 for a in S)
    for x,y in combinations(W,2):
        if x in N[y]:
            assert F[x] & F[y] == {x,y}
        else:
            assert len(F[x] & F[y]) + len(B[x] & B[y]) == 1
    overlap = Counter(len(S & T) for T in choices if T != S)
    assert max(overlap) <= len(S)-k
    second = {T for T in choices if len(S & T) == len(S)-k}
    swapped = set()
    pencils = set()
    disallowed = {x:{y for y in W if F[x] & F[y]} for x in W}
    for C in independent_sets(W,disallowed,k):
        assert set().union(*(F[x] for x in C)) == W
        if set(S).intersection(*(B[x] for x in C)):
            pencils.add(C)
            continue
        U = set().union(*(B[x] for x in C))
        assert len(U) == k
        assert all(sum(a in B[x] for x in C) == t for a in U)
        assert all(sum({a,b} <= B[x] for x in C) == 1 for a,b in combinations(U,2))
        swapped.add((S-U) | C)
    assert pencils == {frozenset(N[a]) for a in S}
    assert swapped == second
    return len(pencils), len(swapped), tuple(sorted(overlap.items()))

if __name__ == "__main__":
    for k,V,E in models():
        N = neighborhoods(k,V,E)
        if k == 2:
            continue
        s,t = {3:(4,2), 7:(15,3)}[k]
        choices = set(independent_sets(V,N,s))
        assert len(choices) == {3:5,7:100}[k]
        results = {examine(V,N,k,t,S,choices) for S in choices}
        assert len(results)==1
        a,b,counts = results.pop()
        print(f'degree {k}, cocliques of size {s} = {len(choices)}')
        print(f'per coclique: {a} pencils, {b} nonpencil packings, overlap frequencies {counts}')
