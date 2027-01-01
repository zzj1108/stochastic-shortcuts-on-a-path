"""Replay a partial 56 by 56 grid from short translation seeds."""
from pathlib import Path
from itertools import combinations, product
from collections import Counter
if not __debug__: raise RuntimeError("Enable assertions")
def expand():
    for line in Path("seed.txt").read_text().splitlines():
        r,c,b,k,l,n,m,o=map(int,line.split())
        for t in range(25):
            x=lambda i,h=0:6+25*h+(t+i)%25
            R=[r,x(0),x(b,1)]
            C=[c,x(k),x(l,int(bool(o&1))),x(n,int(not(o&2))),x(m,1)]
            if o&4:R[1],R[2]=R[2],R[1]
            if o&8:
                R[0],C[0]=C[0],R[0]
                R,C=C,R
            yield R,C
def inspect(charts):
    g=[set() for _ in range(3250)]
    def edge(a,b):
        assert a!=b and b not in g[a]
        g[a].add(b);g[b].add(a)
    edge(0,1)
    row=lambda r:2+r
    col=lambda c:58+c
    p=lambda r,c:114+56*r+c
    for i in range(56):
        edge(0,row(i));edge(1,col(i))
        for j in range(56):
            edge(row(i),p(i,j));edge(col(j),p(i,j))
    mult=Counter()
    for R,C in [(list(range(6)),list(range(6)))]+charts:
        assert len(set(R))==len(R) and len(set(C))==len(C)
        if len(R)!=6:
            assert sorted((len(R),len(C)))==[3,5]
            assert sum(a<6 for a in R)==sum(b<6 for b in C)==1
        for i,r in enumerate(R):
            for j,c in enumerate(C):
                mult[r,c]+=1
                edge(p(r,c),p(R[(i+1)%len(R)],C[(j+1)%len(C)]))
    assert max(map(len,g))<=57
    for v in range(114,3250):
        adj=[u-114 for u in g[v] if u>=114]
        assert len(adj)==len({u//56 for u in adj})==len({u%56 for u in adj})
        assert all(u//56!=(v-114)//56 and u%56!=(v-114)%56 for u in adj)
    # Each two-step path has a unique middle and nonadjacent ends.
    paths={}
    for v,N in enumerate(g):
        for a,b in combinations(N,2):
            assert a not in g[b] and (a,b) not in paths
            paths[a,b]=paths[b,a]=v
    # A Petersen copy must meet the grid since the rest is a tree.
    # Test all claws centred at grid vertices. For the first two branches
    # start with a matched edge of children. Track a lap via the third.
    def step(u,a):return paths.get((u,a))
    found=[]
    for x,N in enumerate(g):
        if x<114:continue
        for a,b,c in combinations(sorted(N,key=lambda u:len(g[u])),3):
            def lap(u):
                v=step(u,b)
                w=step(v,c)
                return step(w,a)
            for u in g[a]-{x}:
                v=lap(u)
                if v is not None and u<v and lap(v)==u: found.append((x,a,b,c,u,v))
    print('partners',len(charts),'total edges',sum(map(len,g))//2,'two-step paths',len(paths)//2)
    print('central cell multiplicities',sorted(Counter(mult[r,c] for r,c in product(range(6),repeat=2)).items()))
    print('Petersen claw witnesses',len(found),found[:3])
    return found
if __name__=='__main__':
    charts=list(expand())
    assert len(charts)==850
    assert len(set((tuple(r),tuple(c)) for r,c in charts))==len(charts)
    assert not inspect(charts)
    # Every subfamily preserves the three forbidden subgraphs.
    sub=[t for i,t in enumerate(charts) if i%25!=24]
    centers=Counter((r[0],c[0]) for r,c in sub)
    assert len(sub)==816 and len(centers)==34 and max(centers.values())==24
    print("after deleting one translate per seed",len(sub),"max single-cell load",max(centers.values()))
