"""Direct checks of the two crossing light tables, without any completion."""
from collections import defaultdict
from itertools import combinations, product
if not __debug__:raise RuntimeError("Enable assertions")

def graph(k,l):
    g=defaultdict(set)
    def edge(u,v):g[u].add(v);g[v].add(u)
    x,y='x','y'
    edge(x,y)
    for i,j in product(range(l),range(k)):
        if min(i,l-i,j,k-j)>1:continue
        edge(x,('r',i));edge(('r',i),(i,j))
        edge(y,('c',j));edge(('c',j),(i,j))
    for j in range(k):
        edge((l-1,j),(0,(j+1)%k))
        edge((0,j),(1,(j+1)%k))
        edge((1,j),(l-1,(j-3)%k))
    for i in range(l):
        edge((i,k-1),((i+1)%l,0))
        edge((i,0),((i+1)%l,1))
        edge((i,1),((i-3)%l,k-1))
    return g

def common(g,x,y):
    z=g[x]&g[y]
    assert len(z)<=1
    return next(iter(z),None)

def petersen(g):
    # At each claw walk six successive matched children.
    # Check chordlessness, ten distinct vertices and 15 edges.
    copies=set()
    for x in g:
        for i,j,k in combinations(g[x],3):
            for a in g[i]-{x}:
                p=[a]
                for v in [j,k,i]*2:
                    z=common(g,p[-1],v)
                    if z is None:break
                    p.append(z)
                if len(p)!=7 or p[0]!=p[6] or p[0]==p[3]:continue
                s=frozenset([x,i,j,k]+p)
                assert len(s)==10 and all(len(g[v]&s)==3 for v in s)
                copies.add(s)
    return copies

def lap(g,i,j,r):
    # Target row r is the first outside label at x.
    u=('r',r)
    for v in [(i,j),'y',('r',i),('c',j),'x']:
        u=common(g,u,v)
        if u is None:return
    return u[1]
for k,l in product((5,6),repeat=2):
    g=graph(k,l)
    bad=[(x,y)for x,y in combinations(g,2)if len(g[x]&g[y])>int(y not in g[x])]
    if k!=l:
        assert bad
        t=(1,k-1)
        assert (l-1,k-4) in g[t] and (4%l,1) in g[t]
        if k==5:assert len(g[t]&g['c',1])>=2
        else:assert len(g[t]&g['r',l-1])>=2
        print(k,l,'incompatible at the crossing')
        continue
    assert not bad
    copies=petersen(g)
    assert len(copies)==(6 if k==6 else 0)
    if k==6:
        for x,t in [('x','r'),('y','c')]:
            own=[s for s in copies if {(t,1),(t,5)}<=s]
            assert len(own)==3 and all(x in s for s in own)
            assert all(len(p&q)==4 for p,q in combinations(own,2))
    assert lap(g,0,0,1)==k-1 and lap(g,0,0,k-1)==1
    assert lap(g,1,k-1,2)==0 and lap(g,k-1,1,k-2)==0
    # All four directed obstructions by shortest paths.
    for flip,sgn in product((False,True),(1,-1)):
        def p(i,j):
            if flip:i,j=j,i
            return (sgn*i%k,sgn*j%k)
        u=p(2,-1)
        for j in range(k):
            v=p(1,j)
            assert v!=u and v not in g[u]
            assert g[u]&g[v] or any(g[w]&g[u] for w in g[v])
    print(k,l,'vertices',len(g),'edges',sum(map(len,g.values()))//2,
          'Petersen copies',len(copies),'blocked targets',4*k)
