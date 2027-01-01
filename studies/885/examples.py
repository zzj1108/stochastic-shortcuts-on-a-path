"""Cross-checks on partial grids and a complete small graph."""
from collections import defaultdict,Counter
from itertools import combinations,product
if not __debug__:raise RuntimeError("Enable assertions")
def link(g,u,v):
    assert u!=v
    g[u].add(v)
    g[v].add(u)
def inspect(g):
    for a,b in combinations(g,2):
        assert len(g[a]&g[b])<=int(b not in g[a])
    found=set()
    for x in g:
        for a,b,c in combinations(g[x],3):
            for start in g[a]-{x}:
                seq=[start]
                for t in [b,c,a,b,c,a]:
                    v=g[seq[-1]]&(g[t]-{x})
                    if not v:break
                    seq.extend(v)
                if len(seq)==7 and seq[-1]==start:
                    s=frozenset([x,a,b,c]+seq)
                    assert len(s)==10 and all(len(g[v]&s)==3 for v in s)
                    found.add(s)
    return len(found)

def scaffold(a,b):
    g=defaultdict(set)
    link(g,'x','y')
    for i in range(a):link(g,'x',('r',i))
    for j in range(b):link(g,'y',('c',j))
    for i,j in product(range(a),range(b)):
        link(g,('r',i),(i,j))
        link(g,('c',j),(i,j))
    return g
for a,b in [(3,5),(3,6),(4,5),(4,6),(5,5),(5,6),(6,6)]:
    g=scaffold(a,b)
    for i,j in product(range(a),range(b)):
        link(g,(i,j),((i+1)%a,(j+1)%b))
    n=inspect(g)
    print("diagonal pattern",a,b,"copies",n)
    assert (n>0)==((a,b)==(3,6))

hist=Counter()
for w in product(range(2),repeat=6):
    g=scaffold(3,6)
    for i,j in product(range(3),range(6)):
        if i<2 or w[j]:link(g,(i,j),((i+1)%3,(j+1)%6))
    n=inspect(g)
    t=sum(w[i]*w[i+3] for i in range(3))
    assert n>=t
    hist[t,n]+=1
print("opposite closure masks (opposite pairs, copies)",sorted(hist.items()))
# A three-edge path, five closures of period four. The remaining
# horizontal arc on the closing row pair detours via a seventh column.
g=scaffold(5,7)
for i,j in product(range(3),range(6)):
    link(g,(i,j),(i+1,(j+1)%6))
for j in range(5):link(g,(3,j),(0,j+1))
for u,v in [((3,5),(0,6)),((3,6),(0,0)),((3,5),(4,0)),((4,5),(0,0))]:
    link(g,u,v)
print("five closures, seven-column detour, copies",inspect(g))

# On the 54 active parents of Study 884, recover the full
# six-by-six and six-by-four patterns from the edge data.
def torus():
    d={}
    for i,j in product(range(6),range(9)):
        a=i*9+j
        for p,q,u in [(1,0,0),(0,1,2*i),(1,1,2*i+1)]:
            b=(i+p)%6*9+(j+q)%9
            for z in range(56):
                k=6 if z<48 else 4
                t=z//k*k+(z+u)%k
                d[a,z,b]=t
                d[b,t,a]=z
    return d
d=torus()
assert len(d)==2*162*56
seen=Counter()
for a in range(54):
    nbr=[b for b in range(54) if (a,0,b) in d]
    assert len(nbr)==6
    edges=set()
    for b in nbr:
        for c in nbr:
            if (b,0,c) not in d:continue
            # A column of the base xA is labelled at A itself.
            f=[d[c,d[b,d[a,z,b],c],a] for z in range(56)]
            if f[0]==1:
                edges.add((b,c))
                for z in range(56):
                    k=6 if z<48 else 4
                    assert f[z]==z//k*k+(z+1)%k
            else: assert f[0]==5
    assert len(edges)==6
    step=dict(edges)
    x=nbr[0]; ring=[]
    while x not in ring:
        ring.append(x)
        x=step[x]
    assert len(ring)==6 and x==ring[0]
    for base in list(range(0,48,6))+[48,52]:
        k=6 if base<48 else 4
        for b,z in product(nbr,range(base,base+k)):
            c=step[b]
            assert d[b,d[a,z,b],c]==d[a,base+(z-base+1)%k,c]
        seen[k]+=1
assert seen=={4:108,6:432}
print("54 original bases, 4 by 6 and 6 by 6",seen[4],seen[6])

# Verify the moment count on a degree-seven control from scratch.
# The two kinds of pentagons have steps 1 and 2, respectively.
g=defaultdict(set)
for a,b in product(range(5),repeat=2):
    for t in range(2):link(g,(t,a,b),(t,a,(b+1+t)%5))
    for c in range(5):link(g,(0,a,b),(1,c,(a*c+b)%5))
assert len(g)==50 and all(len(y)==7 for y in g.values())
assert all(len(g[a]&g[b])==int(b not in g[a]) for a,b in combinations(g,2))
tests=0
for x in sorted(g):
    br=sorted(g[x])
    ch=[sorted(g[a]-{x}) for a in br]
    allc={v for row in ch for v in row}
    assert len(allc)==42
    for m,k in product(range(1,8),range(1,7)):
        sel={v for row in ch[:m] for v in row[:k]}
        load={v:len(sel&g[v]) for v in allc}
        assert sum(load.values())==6*m*k
        assert sum(t*t for t in load.values())+sum(load[v] for v in sel)==m*k*(6+m*k-k)
        tests+=1
print("degree-seven moment tests",tests)
