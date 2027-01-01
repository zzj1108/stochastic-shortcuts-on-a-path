"""Independent graph checks with no external inputs. The local patches
are incomplete graphs. No degree-57 completion is assumed for them."""
from itertools import combinations, product
from collections import Counter,defaultdict
if not __debug__:raise RuntimeError('Enable assertions')
def edge(u,v):
    assert u!=v
    return min(u,v),max(u,v)
def graph(es):
    a=defaultdict(set)
    for u,v in es:
        a[u].add(v)
        a[v].add(u)
    return a
def girth(a):
    return all(len(a[u]&a[v])<=int(v not in a[u]) for u,v in combinations(a,2))
def ring(v):
    return {edge(x,y) for x,y in zip(v,v[1:]+v[:1])}
def cycle6(h):
    return min(tuple(k[j:]+k[:j]) for j in range(6) for k in [h,h[::-1]])
# First 12 vertices, followed by p[i] indexed from 12.
base=ring(list(range(6)))|{(i,6+i%3)for i in range(6)}|{(6+i,9+j)for i,j in product(range(3),repeat=2) if i!=j}
assert len(base)==18
frame=base|{(i,12+i)for i in range(6)}|{(9+i%3,12+i)for i in range(6)}
assert len(frame)==30
extra=[p for p in combinations(range(18),2) if p not in frame and girth(graph(frame|{p}))]
assert set(extra)=={edge(12+i,12+(i+2)%6)for i in range(6)}
print('possible extra edges on 18',extra)
counts=Counter()
for mask in range(64):
    es=frame|{p for i,p in enumerate(extra) if mask>>i&1}
    a=graph(es)
    if not girth(a):continue
    def mu(i,j):
        pair=a[i]&a[j]
        if pair:return next(iter(pair))
        assert j not in a[i]
        x=len(a)
        assert x>=18
        a[x].update([i,j])
        a[i].add(x)
        a[j].add(x)
        return x
    # For each flip read only the current nine-set.
    def walk(q,avoid,level):
        tips=sorted(i for i in q if len(a[i]&q)==2)
        assert len(q)==9 and len(tips)==3
        for x in tips:
            if x==avoid:continue
            y,z=sorted(set(tips)-{x})
            v=mu(y,z)
            assert v not in q and x not in a[v] and a[v]&q=={y,z}
            if level==3:
                assert avoid in (y,z)
                B[edge(v,avoid)]+=1
                oriented.add((avoid,v))
            else:
                old.extend([edge(y,v),edge(z,v)])
                walk(q-{x}|{v},v,level+1)
    B=Counter()
    old=[p for p in base if max(p)<9]
    oriented=set()
    walk(set(range(9)),None,1)
    assert set(old)==frame and len(old)==30
    assert len(oriented)==sum(B.values())==12
    assert not set(B)&frame and max(B.values())<=2
    assert {k for k,v in B.items()if v==2}==es-frame
    assert girth(a)
    counts[len(es-frame)]+=1
print('18-point patches by chord count',sorted(counts.items()))
assert sum(counts.values())==49

# Actual degree-seven Moore graph. Generate all states from far pairs.
A=[set() for _ in range(50)]
def add(u,v):
    A[u].add(v);A[v].add(u)
for i,r in product(range(5),repeat=2):
    add(5*i+r,5*i+(r+1)%5)
    add(25+5*i+r,25+5*i+(r+2)%5)
    for j in range(5):add(5*i+r,25+5*j+(r+i*j)%5)
edges=sorted({edge(i,j) for i in range(50) for j in A[i]})
def common(x,y):
    a,=A[x]&A[y]
    return a
def dist(e,f):
    if e==f:return 0
    if set(e)&set(f):return 1
    if any(v in A[u] for u in e for v in f):return 2
    return 3
assert len(edges)==175 and all(len(t)==7 for t in A)
assert all(len(A[u]&A[v])==int(v not in A[u])for u,v in combinations(range(50),2))
cs=Counter()
for e,f in combinations(edges,2):
    if dist(e,f)!=3:continue
    u,v=e
    for x,y in [f,f[::-1]]:
        cs[cycle6([u,v,common(v,x),x,y,common(y,u)])]+=1
assert len(cs)==5250 and set(cs.values())=={3}
cc,ct,tt=Counter(),Counter(),Counter()
for h in cs:
    C=ring(h)
    T={edge(h[i],common(h[i],h[(i+3)%6]))for i in range(6)}
    assert len(C)==len(T)==6 and not C&T
    cc.update(product(C,C))
    ct.update(product(C,T))
    tt.update(product(T,T))
hist=Counter()
for e,f in product(edges,repeat=2):
    k=dist(e,f)
    z=(cc[e,f],ct[e,f],tt[e,f])
    assert z==[(180,0,180),(30,30,15),(5,10,5),(2,0,4)][k]
    hist[(k,z)]+=1
print('degree seven states',len(cs),'ordered pairs',sum(hist.values()))
for (k,z),n in sorted(hist.items()):print('class',k,'CC CT TT',*z,'pairs',n)
