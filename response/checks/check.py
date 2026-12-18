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

def graphs():
    for n in range(2,6):
        V=range(n)
        P=list(combinations(V,2))
        for b in product((0,1),repeat=len(P)):
            E={e for e,t in zip(P,b) if t}
            D=dist(V,E)
            if len(D)==n*n:
                yield V,E,D,set(P)-E

count=0
for V,E,D,M in graphs():
    gains=[sum(D.values())-sum(dist(V,E|{e}).values()) for e in M]
    assert all(x>=2 for x in gains)
    assert (max(D.values())<=2)==all(x==2 for x in gains)
    if max(D.values())<=2:
        assert sum(D.values())-sum(dist(V,E|M).values())==2*len(M)
    count+=1
print("Connected labeled graphs checked:",count)
