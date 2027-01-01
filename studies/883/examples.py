"""Independent partial graphs and normalized matching tables."""
from collections import defaultdict,Counter
from itertools import combinations,permutations,product
from random import Random
if not __debug__:raise RuntimeError("Assertions required")
def add(E,a,b):
    assert a!=b
    E[a].add(b)
    E[b].add(a)
def check(E):
    for a,b in combinations(E,2):
        assert len(E[a]&E[b])<=int(a not in E[b])
# One root, four parents, four children per parent.
E=defaultdict(set)
for i in range(4):
    add(E,'x',i)
    for j in range(4):
        add(E,i,(i,j))
        if i:
            add(E,(0,j),(i,j))
            add(E,(i,j),(i%3+1,(j+1)%4))
check(E)
assert len(E)==21
def follow(z,i):
    u=[q for q in E[z] if type(q)==tuple and q[0]==i]
    assert len(u)==1
    return u[0]
checks=0
for a,b,c,d in permutations(range(4)):
    for j in range(4):
        start=(a,j)
        v=[start]
        for i in [b,c,a]*4:v.append(follow(v[-1],i))
        assert len(set(v))==12 and v[-1]==start
        for i in range(12):
            m,=E[v[i]]&E[v[(i+4)%12]]
            assert d in E[m]
        # At a, fix x and the two consecutive a-children as branches.
        # Between the three other row parents this gives a 3-cycle.
        u,w=v[0],v[3]
        q=b
        rows=[]
        for _ in range(3):
            rows.append(q)
            y=follow(u,q)
            z,=E[y]&E[w]
            q=z[0]
        assert q==b and set(rows)=={b,c,d}
        checks+=1
print('special chart vertices',len(E),'ordered tests',checks)

# Period six. The two children of the fourth branch meet the
# indicated stride triples. Test the full induced ten-set.
E=defaultdict(set)
for i in range(4):add(E,'x',i)
for i in range(18):
    add(E,i%3,('v',i))
    add(E,('v',i),('v',(i+1)%18))
for j in [0,9]:
    add(E,3,('d',j))
    for i in (j,j+4,j+8):add(E,('d',j),('v',i))
check(E)
U=['x',0,3,2,('v',0),('d',0),('v',8),('v',9),('d',9),('v',17)]
assert len(set(U))==10 and all(len(E[u]&set(U))==3 for u in U)
assert all(len(E[u]&E[v]&set(U))==int(v not in E[u]) for u,v in combinations(U,2))
print('period-six subgraph order',len(U),'edges',sum(len(E[u]&set(U)) for u in U)//2)

# These are purely permutation tests. Rows are the nonidentity
# translations followed by random Latin trades preserving disjointness.
rng=Random(883)
def permcheck(n,factor):
    J=range(n)
    G={c:[(a+c)%n for a in J]for c in range(1,n)}
    for _ in range(n*factor):
        c,d=rng.sample(list(G),2)
        j=rng.randrange(n)
        indices=[]
        while j not in indices:
            indices.append(j)
            j=G[d].index(G[c][j])
        for j in indices:G[c][j],G[d][j]=G[d][j],G[c][j]
    assert all(set(g)==set(J)for g in G.values())
    arc={(a,g[a]):c for c,g in G.items()for a in J}
    assert len(arc)==n*(n-1) and all(a!=b for a,b in arc)
    p={(c,a):arc[g[a],a]for c,g in G.items()for a in J}
    def cycle(g,a):
        w=[a]
        while g[w[-1]]!=a:w.append(g[w[-1]])
        return w
    L=V=R=0
    direct=Counter()
    brute=Counter()
    for c,g in G.items():
        for a in J:
            b=g[a]
            assert (p[p[c,b],b]==c)==(p[c,a]==p[c,b])
            orbit=cycle(g,a)
            if len(orbit)<5:continue
            V+=1
            R+=int(len(orbit)>=6)
            L+=p[c,a]!=p[c,b]
            for r in range(4,9):
                w=[orbit[i%len(orbit)]for i in range(r)]
                direct[r]+=len({p[c,j]for j in w})==1
    for c,d in permutations(G,2):
        for a in J:
            j=a
            seen={a}
            for r in range(1,9):
                h=G[c][j]
                if G[d][h]!=j:break
                seen.add(h)
                j=h
                if r>=4 and len(seen)>=5:brute[r]+=1
    assert direct==brute
    for r in range(4,9):
        assert direct[r]%2==0 and direct[r]<=V<=direct[r]+(r-1)*L
    print('table',n,'factor',factor,'V R breaks',V,R,L,'X(4..8)',*[direct[r] for r in range(4,9)])
for n in (6,8,12,16,28,56):
    for factor in (0,1,4):permcheck(n,factor)
