"""Exhaustive cross-checks on actual Moore graphs, using Python's standard library."""
from collections import Counter
from itertools import combinations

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



def pentagons(V,N):
    cycles=set()
    for a in V:
        for b,c in combinations(N[a],2):
            for d in N[b]-{a}:
                for e in N[c] & N[d]:
                    S=frozenset([a,b,c,d,e])
                    assert len(S)==5 and all(len(N[v]&S)==2 for v in S)
                    cycles.add(S)
    return cycles

def layers(V,N,S,r,k):
    near=set().union(*(N[a] for a in S))-S
    far=set(V)-S-near
    L=(S,near,far)
    s=r*r+1
    expected=((r,k-r,0),(1,r*r-r,k+r-s),(0,s,k-s))
    assert tuple(map(len,L))==(s,s*(k-r),(k-r)*(k+r-s))
    for j,cell in enumerate(L):
        for x in cell:
            assert tuple(len(N[x]&U) for U in L)==expected[j]
    fibers={a:N[a]-S for a in S}
    for a,A in fibers.items():
        assert len(A)==k-r
        assert all(len(N[x]&A)==1 for x in far)
        for b,B in fibers.items():
            assert all(len(N[x]&B)==int(a!=b and a not in N[b]) for x in A)
    return far

def check(k,V,E,r):
    N=neighborhoods(k,V,E)
    cores={frozenset(t) for t in E} if r==1 else pentagons(V,N)
    assert len(cores)==(15 if r==1 else 1260)
    remote={S:layers(V,N,S,r,k) for S in cores}
    # Enumerate companions directly among all induced regular sets, not via components.
    other={S:{T for T in cores if T<=remote[S]} for S in cores}
    maximal=set()
    partial=set()
    for S,X in other.items():
        assert len(X)<=2*r and len(X)+1!=2*r
        assert all(other[T]|{T}==X|{S} for T in X)
        maximal.add(frozenset(X|{S}))
        for P in combinations(X,2*r-1):
            family=frozenset(P+(S,))
            remaining=set.intersection(*(remote[T] for T in family))
            extra={W for W in cores if W<=remaining}
            assert extra=={frozenset(remaining)}
            partial.add(family)
    for F in maximal:
        S=next(iter(F))
        rows=set(V)-S-remote[S]
        assert len(rows)==(r*r+1)**2
        symbol={}
        for T in F:
            assert rows==set(V)-T-remote[T]
            for x in rows:
                a,=N[x]&T
                symbol[x,T]=a
        for T,U in combinations(F,2):
            assert len({(symbol[x,T],symbol[x,U]) for x in rows})==len(rows)
    print('host',k,'internal degree',r,'cores',len(cores),
          'maximal packings by size',dict(sorted(Counter(map(len,maximal)).items())),
          'unique extensions',len(partial))

if __name__=='__main__':
    for k,V,E in models():
        if k in (3,7):
            check(k,V,E,1 if k==3 else 2)
    # Quotient arithmetic only. There is no input graph of degree 57.
    cells=(50,2500,700)
    Q=((7,50,0),(1,42,14),(0,50,7))
    for i in range(3):
        assert sum(Q[i])==57
        for j in range(3):
            assert cells[i]*Q[i][j]==cells[j]*Q[j][i]
            assert sum(Q[i][t]*Q[t][j] for t in range(3))+Q[i][j]==56*(i==j)+cells[j]
    assert cells[2]-13*cells[0]==50
    print('degree 57: arithmetic only, residual order after 14 cores = 50')
