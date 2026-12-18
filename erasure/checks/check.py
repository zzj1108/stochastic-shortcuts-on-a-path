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
    for F in list(failures(k,V,E))+[E,{e for e in E if 0 in e}]:
        D=dist(V,E-F)
        L=sum(D.get((a,b),3)>2 for a,b in product(V,repeat=2))
        b=Counter(i for e in F for i in e)
        P=sum(bool(set(e)&set(f)) for e,f in combinations(F,2))
        assert L==sum(s*(2*k-s) for s in b.values())==2*(2*k-1)*len(F)-2*P
        count+=1
    print(k,count,"degree identities checked")
