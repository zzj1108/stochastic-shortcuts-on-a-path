from itertools import combinations, product
from collections import deque, Counter

def dist(V,E):
    N={x:[] for x in V}
    for x,y in E:
        N[x].append(y)
        N[y].append(x)
    D={}
    for x in V:
        D[x,x]=0
        q=deque([x])
        while q:
            u=q.popleft()
            for v in N[u]:
                if (x,v) not in D:
                    D[x,v]=D[x,u]+1
                    q.append(v)
    return D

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

for k,V,E in models():
    N=neighborhoods(k,V,E)
    for x,y in E:
        assert dist(V,E-{(x,y)})[x,y]==4
        assert sum(len(N[a]&N[b]) for a in N[x]-{y} for b in N[y]-{x})==(k-1)**2
    print(k,len(E),"edges checked;",(k-1)**2,"detours each")
