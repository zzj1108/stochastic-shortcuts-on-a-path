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

def failures(k,V,E):
    if k<=3:
        for m in range(k):
            yield from map(set,combinations(sorted(E),m))
    else:
        import random
        rng=random.Random(4617)
        for m in range(7):
            yield set(sorted(e for e in E if 0 in e)[:m])
            for _ in range(8):
                yield set(rng.sample(sorted(E),m))

for k,V,E in models():
    neighborhoods(k,V,E)
    count=0
    for F in failures(k,V,E):
        D=dist(V,E-F)
        assert len(D)==len(V)**2 and max(D.values())==(4 if F else 2)
        assert all(D[e]==4 for e in F)
        assert all(D[e]<=3 for e in set(combinations(V,2))-E)
        count+=1
    print(k,count,"fault sets verified")
