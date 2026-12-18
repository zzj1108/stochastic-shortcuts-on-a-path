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

rows=0
for V,E,D,M in graphs():
    N={x:{y for y in V if D[x,y]==1} for x in V}
    k=max(map(len,N.values()))
    for x in V:
        r=[(y in N[x])+len(N[x]&N[y]) for y in V if x!=y]
        assert k*k+1+r.count(0)==len(V)+k*(k-len(N[x]))+sum(k-len(N[y]) for y in N[x])+sum(max(0,t-1) for t in r)
        rows+=1
print("Verified rows:",rows)
