"""Local host tests. All rows and columns are coded independently, modulo five
only on 0..4. This checks prescribed edges and link records, not a completion."""
from collections import defaultdict, Counter
from itertools import combinations, product, permutations
if not __debug__:raise RuntimeError('Enable assertions')

def ring(c):
    return list(zip(c,c[1:]+c[:1]))
def cross():
    for i in range(5):
        for u,v in [((4,i),(0,(i+1)%5)),((0,i),(1,(i+1)%5)),((1,i),(4,(i+2)%5))]:
            yield u,v
            yield u[::-1],v[::-1]
def short(edges):
    g=defaultdict(set)
    def add(u,v):
        g[u].add(v)
        g[v].add(u)
    for p,q in list(cross())+edges:
        add(p,q)
        for i,j in [p,q]:
            add((i,j),('r',i))
            add((i,j),('c',j))
    return {3 if q in g[p] else 4 for p,q in combinations(g,2)
            if len(g[p]&g[q])>int(q not in g[p])}
assert not short([])
def tight(k,mode,r=5,x=5):
    def flip(i):return -i%5 if i<5 else i
    def cell(i,j):
        if mode==1:return flip(j),flip(i)
        if mode==2:return j,i
        return i,j
    e=[]
    for i,v in [(2,[x,4,0]+list(range(1,k+1))), (r,list(range(k,5))+[x])]:
        for u,w in ring(v):e.append((cell(1,u),cell(i,w)))
    return e
for k in (1,2,3):
    assert not short(tight(k,0))
    for h in (1,2,3):
        bad=short(tight(k,0)+tight(h,1))
        assert bad
        print('opposite exits',k,h,'shortest obstruction',min(bad))
        if k==1 or h==1:
            for r,x in product([5,6],repeat=2):
                assert short(tight(k,0)+tight(h,2,r,x))
# Sole external line with one cycle of length six. Its positions
# are the four nonzero indices and the external columns 5,6.
six=0
for rest in permutations([2,3,4,5,6]):
    p=ring([1]+list(rest))
    if (1,2) not in p or (3,4) not in p:continue
    links=[((5,i),(4,j))for i,j in p]+[((5,j),(1,i))for i,j in p]
    assert short(links)
    six+=1
print('single six-cycles contradicted',six)
assert six==6
# Two length-four links via an external row.
res=ring([2,3,4,5])
assert 3 in short([((1,i),(5,j))for i,j in res]+[((5,i),(4,j))for i,j in res])
# Tight exit at 3, and a five-cycle on the opposite two links.
p=set(ring([4,0,1,2,3,5]))
assert max(len(p&set(ring([4,0,1,y,z])))for y in [5,6]
           for z in [2,3,5,6,7]if z!=y)==3
def optional(v):return v==0 or v>=3
def halves(m):
 for a in range(4,15):
  for z,e in product(range(11),repeat=2):
   d=a+m+z+e
   if d%2 or d<10 or d>18 or not optional(z) or not optional(e):continue
   if z+e==0 and a!=m:continue
   yield a,z,e,d
def generate():
 for m in range(4,15):
  for (a,z,e,d),(b,y,f,u) in product(halves(m),repeat=2):
   if not 22<=d+u<=28:continue
   for s,t in product(range(14,21,2),repeat=2):
    E=68-s-t-u-d
    if E<12:continue
    g,h=s-5-a-y,t-5-b-z
    if g<3 or h<3 or not optional((E-e-f-g-h)//2):continue
    if E==12 and any(v%3 or v>6 for v in (e,f,g,h)):continue
    if s==14 and a+g!=9 or t==14 and b+h!=9:continue
    if t<16 or s==14 and a<5:continue
    yield s,t,d,u,E,a,b,m,z,y,e,f,g,h
# Check all normalized rows before using the frontier test.
def obstruction(v):
    s,t,d,u,E,a,b,m,z,y,e,f,g,h=v
    if a==4 and g==3 or b==4 and h==3:return 'disjoint steps'
    if not e and (a==4)!=(m==4) or not f and (b==4)!=(m==4):
        return 'unequal frontiers'
    if a==5:
        assert E==14 and h==6 and h not in {i+j for i in (0,3) for j in (0,4)}
        return 'external 6+8'
    assert s==14 and a==6
    if d==12:
        assert m==6
        if u==12:
            assert b==6 and not e+f
            return 'propagated exit'
        assert (u,b)==(14,5)
        return 'arc union'
    assert (u,d,m,e)==(10,14,5,0)
    return 'propagated exit'
rows=list(generate())
assert len(rows)==9 and sum(r[0]==16 for r in rows)==4
for v in rows:print('row',*v,obstruction(v))
print('eliminations',sorted(Counter(map(obstruction,rows)).items()))
# Three external rows force E=18, both outer lines tight.
assert all((9-a)%3 or (9-b)%3 for a,b in ((4,5),(5,4)))
for x in range(5,8):
    assert not any({(4,x),(1,2)}<=set(ring(c)) for c in permutations(range(8),3))
# In a cyclic 4 by 5, internal meetings fail at each step.
grid={frozenset(((i,j),((i+1)%4,(j+1)%5))) for i,j in product(range(4),range(5))}
def adj(x,y):return frozenset((x,y)) in grid
for i,j in product(range(4),range(5)):
    p=(i,j);q=((i+1)%4,(j+2)%5)
    u=((i-1)%4,(j-1)%5);v=((i+2)%4,(j+3)%5)
    assert adj(p,u) and adj(q,v) and adj(u,v)
    assert len({p[0],q[0],u[0],v[0]})==4
    walk=[((i+b)%4,(j+2*b)%5) for b in range(5)]
    assert walk[0]!=walk[-1] and walk[0][0]==walk[-1][0]
print('cyclic 4 by 5 walks checked',20)
# Active pairs in a six-branch star form K6 minus a matching.
branches=set(range(6))
allpairs=set(combinations(range(6),2))
graphs=0
for k in range(4):
    for miss in combinations(sorted(allpairs),k):
        if len(set(sum(miss,())))!=2*k:continue
        edges=allpairs-set(miss)
        nb=[{j for j in branches-{i} if tuple(sorted((i,j))) in edges} for i in branches]
        # a complete link forces all pairs in its neighbourhood
        eligible=[i for i in branches if len(nb[i])==4 and
                  all(tuple(sorted(pair)) in edges for pair in combinations(nb[i],2))]
        assert len(eligible)<=2
        graphs+=1
print('six-branch graphs',graphs)
def degreeSeven():
    G=[set() for _ in range(50)]
    def edge(i,j):
        G[i].add(j); G[j].add(i)
    for i in range(5):
        for a in range(5):
            edge(5*i+a,5*i+(a+1)%5)
            edge(25+5*i+a,25+5*i+(a+2)%5)
            for j in range(5):edge(i*5+a,25+5*j+(i*j+a)%5)
    def meet(u,v):
        z,=G[u]&G[v]
        return z
    for u,v in combinations(range(50),2):
        assert len(G[u])==len(G[v])==7
        assert len(G[u]&G[v])==(0 if v in G[u]else 1)
    edges=list((x,y) for x in range(50) for y in sorted(G[x]) if x<y)
    def far(e,f):return all(x!=y and y not in G[x] for x in e for y in f)
    D=set()
    owners=defaultdict(set)
    for i,j in combinations(range(175),2):
        e,f=edges[i],edges[j]
        prod=sum(x==y or y in G[x] for x in e for y in f)
        # off diagonal of J-Id+Mᵀ(Id-A)M
        assert int(far(e,f))==1+2*len(set(e)&set(f))-prod
        if not far(e,f):continue
        D.add((i,j))
        a,b=e
        for c,d in (f,f[::-1]):
            h=[a,b,meet(b,c),c,d,meet(d,a)]
            tips=[meet(h[k],h[k+3]) for k in range(3)]
            last=meet(tips[0],tips[1])
            assert last in G[tips[2]]
            P=frozenset(h+tips+[last])
            assert len(P)==10 and all(len(G[x]&P)==3 for x in P)
            owners[P].add((i,j))
    assert len(D)==7875 and len(owners)==525 and all(len(v)==15 for v in owners.values())
    units=[{i for i,e in enumerate(edges) if set(e)<=p} for p in owners]
    assert all(len(u)==15 for u in units)
    pairs=Counter(p for u in units for p in combinations(sorted(u),2))
    assert len(pairs)==175*174//2 and all(pairs[v]==1 for v in D)
    print('degree seven: supports',len(units),'edge pairs',len(pairs),'far',len(D),
          'common multiplicities',sorted(Counter(pairs.values()).items()))
    counts=[]
    for r in (1,2,5,10,25,75,150,300,525):
        U=set.union(*units[:r])
        V={v for i in U for v in edges[i]}
        missing=sum(i not in U and set(e)<=V for i,e in enumerate(edges))
        F=2*sum(i in U and j in U for i,j in D)
        assert F>=30*r+12*missing
        counts.append((r,missing,F-30*r))
    assert max(t[1]for t in counts)>0
    print('degree seven: (copies, omitted internal edges, unused ordered pairs)',counts)
degreeSeven()
