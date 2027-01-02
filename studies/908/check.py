"""Standalone arithmetic and construction checks. Python 3.11+, standard library."""
from pathlib import Path
from itertools import product, combinations_with_replacement
from math import comb
from collections import Counter
import ast,re
if not __debug__:raise RuntimeError("Enable assertions")
names="Model P904 Star Repair Costs Joint Trade Cuts Repeat".split()
num=0
for name in names:
    src=Path(name+'.lean').read_text()
    log=Path(name+'.log').read_text().splitlines()
    assert not re.search(r'\b(unsafe|partial_fixpoint|admit|axiom|sorry|native_decide)\b',src)
    declared=re.findall(r'^(?:@\[simp\] )?theorem ([\w.]+)',src,re.M)
    reports=re.findall(r'^#print axioms (.+)$',src,re.M)
    assert len(log)==len(declared)==len(reports)==len(set(reports))
    for n,a,s in zip(declared,reports,log):
        assert a.endswith('.'+n) and s.startswith("'"+a+"' ")
        if not s.endswith('does not depend on any axioms'):
            deps=s.split('depends on axioms: [')[1].removesuffix(']').split(', ')
            assert set(deps)<={'Classical.choice','propext','Quot.sound'}
    print(name,"theorem reports",len(log))
    num+=len(log)
print("Total reports",num)
S=Path('Trade.lean').read_text()
read=lambda n: ast.literal_eval(re.search(r'^def '+n+r' : .+? := (\[.*\])$',S,re.M)[1])
replacement=read('rows')
cyc=read('cycles')
base=[1,7,14,28]
def old(c,x):
    a,t=divmod(c,7)
    i,y=divmod(x,7)
    j=i^a
    return 7*j+(y+(t if i<=j else 1-t))%7
X=range(56)
C=range(1,56)
def parts(p):
    assert sorted(p)==list(X)
    got=set(); result=[]
    for x in X:
        if x in got:continue
        r=x; L=[]
        while r not in got:
            got.add(r);L.append(r);r=p[r]
        assert r==x
        result.append(L)
    return result

R0={c:[old(c,x) for x in X] for c in C}
R=R0|dict(zip(base,replacement,strict=True))
assert [parts(R[c]) for c in base]==cyc
def partial(T):
    G=[set() for _ in range(3250)]
    def child(c,x):return 58+56*c+x
    def join(x,y):
        assert x!=y and y not in G[x]
        G[x].add(y);G[y].add(x)
    for c in range(57):
        join(0,c+1)
        for x in X:join(c+1,child(c,x))
    for x in X:join(child(0,x),child(1,x))
    for c,p in T.items():
        for x,y in enumerate(p):
            join(child(c+1,x),child(0,x))
            join(child(c+1,x),child(1,y))
    assert Counter(map(len,G))=={57:170,3:3080}
    for x,N in enumerate(G):
        pairs=set()
        for y in N:
            assert not N&G[y] and not pairs&G[y]
            pairs.update(G[y]-{x})
    hist=Counter(tuple(sorted(map(len,parts(p)))) for p in T.values())
    assert all(len(k)%2==0 and min(k)>=3 for k in hist)
    assert sorted((x,y) for p in T.values() for x,y in enumerate(p))==[(x,y) for x in X for y in X if x!=y]
    print("No triangles or squares. Cycles",sorted(hist.items()))
    return sum((56-max(k))*m for k,m in hist.items())
assert (partial(R0),partial(R))==(2352,2264)
assert sum(c//7!=0 for c in C)==49
assert comb(55,2)*56-49*56//2==81788 and 81788//56==1460
print("907 endpoint shortage",49*56,"whole block cap",1460)
H=[[sum(p[x]==R0[c][x] for x in X) for c in base] for p in replacement]
assert H==[[14,10,12,20],[14,26,10,6],[14,10,10,22],[14,10,24,8]]
assert all(sum(r)==56 for r in H+list(zip(*H)))
print("Four mixed rows",H)
def delta(x,y):return (x//7)^(y//7)
def dot(a,b):return (a&b).bit_count()%2
def error(g):
    b=sorted([sum(g[x]^g[y] for x,y in enumerate(p)) for p in R.values()],reverse=True)
    return sum(56-v for v in b[:28])+sum(b[28:])
margins=[error([dot(i,x//7) for x in X]) for i in range(1,8)]
assert margins==[60,64,84,68,96,96,84]
for c in set(C)-set(base):
    p=R[c]
    for x in X:
        y=p[p[x]] if c//7 else p[x]
        assert y//7==x//7 and y!=x
masks=[]
for g in product(range(2),repeat=8):
    if sum(g)!=4:continue
    mix=[sum(g[i]^g[i^j] for i in range(8)) for j in range(8)]
    if not all(v in [0,8] for v in mix):
        assert sum(0<v<8 for v in mix)>=6 and error([g[x//7] for x in X])>=504
    masks.append(error([g[x//7] for x in X]))
assert min(masks)==60
defect=sum(delta(x,y)!=c//7 for c,p in R.items() for x,y in enumerate(p))
color={c:c//7 for c in C}
color[14],color[28]=color[28],color[14]
best=sum(delta(x,y)!=color[c] for c,p in R.items() for x,y in enumerate(p))
assert best==sum(margins)//4==138
print("70 balanced block masks. Affine costs",margins,"raw and optimal errors",defect,best)
assert sum(max(h[1:]) for h in H)==92
print("Four branch shortages",[max(h[1:]) for h in H])
# Independently enumerate the tag multisets, retaining only necessary conditions.
for r in range(4,15):
    bests=[]
    for tup in combinations_with_replacement(range(8),r):
        if any(tup.count(i)>7-int(i==0) for i in set(tup)):continue
        ms=[sum(dot(a,t) for t in tup) for a in range(1,8)]
        k=r-tup.count(0)
        assert sum(ms)==4*k and sum(m*(m-1) for m in ms)>=2*k*(k-1)
        if min(ms)<2 or max(ms)==r:continue
        bests.append(sum(next(i for i in range(14,29) if 2*m*(4*i-56)>=4*i) for m in ms))
    opt=min(bests,default=None)
    assert opt==[None,122,116,112,112,111,109,108,107,106,105][r-4]
    print("r",r,"necessary seven-cut floor",opt)
# Check every five-tag multiset and the shared charges.
accepted=0
for tags in combinations_with_replacement(range(8),5):
    support=[{i for i,z in enumerate(tags) if dot(j,z)} for j in range(1,8)]
    if not all(2<=len(x)<=4 for x in support):continue
    accepted+=1
    if 0 in tags:
        assert sum({2:76,3:68,4:64}[len(x)] for x in support)>=520
        continue
    assert any(len(x)==4 for x in support)
    for x in support:
        if len(x)!=4:continue
        i,=set(range(5))-x
        assert sorted(len(u) for u in support if i not in u)==[2,2,4]
        assert all(sum(i in u and k not in u for u in support)==2 for k in x)
assert accepted==56
tags=[3,4,5,6,7]
matrix=[[24,4,8,8,12],[8,36,0,12,0],[8,9,33,3,3],[8,1,9,29,9],[8,6,6,4,32]]
assert all(sum(row)==56 for row in matrix+list(zip(*matrix)))
assert sum(56-row[i] for i,row in enumerate(matrix))==126
T=[]
for j in range(1,8):
    rows=[i for i,z in enumerate(tags) if dot(j,z)]
    q=[sum(row[i] for i in rows) for row in matrix]
    assert all(x%2==0 for x in q)
    t=sum(56-x if i in rows else x for i,x in enumerate(q))
    assert t%4==0 and all(112-q[i]<=t for i in rows)
    T.append(t)
assert sum(T)==4*126
print("Admissible five-tag multisets",accepted,"tight marginal costs",T)
# Cross-check repeat factors on the two smaller diameter-two Moore graphs.

def small(d):
    N=[set() for _ in range(d*d+1)]
    def edge(a,b):
        N[a].add(b)
        N[b].add(a)
    if d==3:
        for j in range(5):
            edge(j,(j+1)%5)
            edge(5+j,5+(j+2)%5)
            edge(j,5+j)
    else:
        for i,j in product(range(5),repeat=2):
            edge(5*i+j,5*i+(j+1)%5)
            edge(25+5*i+j,25+5*i+(j+2)%5)
            for k in range(5):edge(5*i+j,25+5*k+(i*k+j)%5)
    for v,L in enumerate(N):
        assert v not in L and len(L)==d
        for a in range(v):assert len(N[a]&L)==int(a not in L)
    return N
for d in (3,7):
    graph=small(d)
    for u,nb in enumerate(graph):
        for v in range(u):
            if v in nb:continue
            z=sum(j not in graph[i] and i!=j for i in nb|{u} for j in graph[v]|{v})
            assert z==d*d+d-1
    print("Degree",d,"nonedge rectangles",z)
assert 57**2+57-1==3305 and 1652*5187000==8568924000
# Enumerate every integer partition of 56 without a singleton.
def partitions(n,k=2):
    if not n:
        yield ()
    for j in range(k,n+1):
        for rest in partitions(n-j,j):
            yield (j,)+rest
hist=Counter()
for p in partitions(56):
    if len(p)%2:continue
    f=p.count(2)
    tail=56-p[-1]
    plus=max(0,p[-1]-4)
    assert 3<=tail+f and tail<=54 and 2*(tail+plus)<=104+f
    hist[f==0]+=1
assert 52*95095000==4944940000 and 54*95095000==5135130000
assert 3305*111==366855 and 52*3305==171860
print("Even partitions with and without 2-cycles",hist[False],hist[True])
print("No certificate of a complete Moore graph or of positive Petersen count.")

