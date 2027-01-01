"""Audit all Lean reports and independently check the numerical boundaries."""
from pathlib import Path
import re
from itertools import product
from fractions import Fraction
if not __debug__:raise RuntimeError("Enable assertions")
for filename,report in [("P890.lean","build.log")]:
    src=Path(filename).read_text()
    assert not re.search(r'\b(unsafe|partial_fixpoint|admit|axiom|sorry|native_decide)\b',src)
    names=re.findall(r'^#print axioms (.+)$',src,re.M)
    log=Path(report).read_text().splitlines()
    decl=re.findall(r'^(?:@\[simp\] )?theorem (\w+)',src,re.M)
    assert len(names)==len(set(names))==len(log)==len(decl)
    for a,n,s in zip(decl,names,log):
        assert a==n.split('.')[-1] and s.startswith("'"+n+"' ")
        if s.endswith('does not depend on any axioms'):continue
        deps=s.split('depends on axioms: [')[1].removesuffix(']').split(', ')
        assert set(deps)<={'Classical.choice','propext','Quot.sound'}
    print("Lean theorem reports",len(log))
C=92625*56**2
assert 28*C==8133216000
assert (28*C)//3==2711072000
for n,m in [(882,22360),(876,22521),(874,22575),(873,22602)]:
    assert (m-1)*3*4*(n-40)*36<28*C<=m*3*4*(n-40)*36
    print("cap",n,"many rectangles",m)
# Second implementation of the one-edge and two-edge tests. Work with
# translated offsets and pairs of common neighbours, not fresh()/conf.
import grid as o
import parts as c
from itertools import combinations
def independent(es):
    g=[set() for _ in range(36)]
    ab={(min(a,b),max(a,b)) for a,b in es}
    for a,b in ab:
        if a//6==b//6 or a%6==b%6:return False
        if (6*(a//6)+b%6,6*(b//6)+a%6) in ab:return False
        g[a].add(b);g[b].add(a)
    for v,N in enumerate(g):
        if len({w%6 for w in N})!=len(N) or len({w//6 for w in N})!=len(N):return False
    seen=set()
    for N in g:
        for x,y in combinations(sorted(N),2):
            if (x,y) in seen or x in g[y]:return False
            seen.add((x,y))
    return True
core={tuple(sorted([6*r+c,6*((r+1)%6)+(c+1)%6])) for r,c in product(range(6),repeat=2)}
assert core==o.core
edges=[e for e in combinations(range(36),2)if e not in core and independent(core|{e})]
assert edges==o.edges
for i,j in combinations(range(len(edges)),2):
    assert independent(core|{edges[i],edges[j]})==(j not in o.conf[i])
from itertools import permutations
for n,target in [(1,o.two),(2,o.one)]:
    ans=set()
    for R in combinations([2,3,4],n):
        for A,B in product(permutations([2,3,4],n),repeat=2):
            if set(A)==set(B):continue
            E={(0,6*r+c)for r,c in zip(R,A)}|{(c,6*r)for r,c in zip(R,B)}
            if all(independent(core|{e,f})for e,f in combinations(E,2)):
                ans.add((9-sum(R) if n==2 else 0,tuple(zip(R,A)),tuple(zip(R,B))))
    assert sorted(ans)==target
# Verify normalization by explicit incidence under translations and swap.
def turn(node):
    (x,i),(y,j)=node
    if (y//6-x//6+y%6-x%6)%6==4:
        x,y=y,x;i,j=j,i
    if i>=8:
        assert j>=8 and x//6==y//6
        return ((0,i-8),(6*((y%6-x%6)%6),j-8))
    assert j<8 and x%6==y%6
    return ((0,i),(6*((y//6-x//6)%6),j))
assert {turn(node)for node in o.nodes}=={o.nodes[i]for i in c.roots}
assert [sum(1 for i in range(16)if o.dest(o.shift(0,*d),i)==0)
    for d in [(2,0),(4,0),(0,2),(0,4),(3,0),(0,3)]]==[2,2,2,2,4,4]
print('second grid test, signatures and normalization agree')
from collections import Counter
# Rebuild all full triples directly by support, including a missing edge
# in a three-vertex path. Try two sources at every deficient receiver.
def check_packets():
    packets=set()
    for flip,r in product(range(2),range(6)):
        line=[6*r+j if flip else r+6*j for j in range(6)]
        for X in combinations(line,3):
            group=set(X)
            opts=[[(x,i)for i in range(32)if set(o.links(x,i))<=group]for x in X]
            for t in product(*opts):
                if all(o.comp(p,q)for p,q in combinations(t,2)):
                    packets.add((X,t))
    for x in range(36):
        arms=[p for p in c.L if p[1]<16 and o.dest(*p)==x]
        for p,q in combinations(arms,2):
            if p[0]!=q[0] and o.comp(p,q):
                packets.add((tuple(sorted([x,p[0],q[0]])),(p,q)))
    assert sorted(packets)==c.B
    assert all(c.normB(b)in packets for b in packets)
    print('independent support check',len(packets))
check_packets()
# Independent rooted clique recursion. Generate one combined list of
# doubles and three-site packets per root. The order differs from audit.
def independent_paths():
    def fits(a,b):
        return not a[0]&b[0] and all(c.join(p,q)for p in a[1]for q in b[1])
    triples=[(set(v),p,1,i)for i,(v,p)in enumerate(c.B)]
    doubles=[({u[0]for u in p},p,2,i)for i,p in enumerate(o.nodes)]
    def explore(pool,weight,ds,ts):
        if weight>=4 and len(ds)+len(ts)<=10:yield tuple(sorted(ds)),tuple(sorted(ts))
        while pool:
            v=pool.pop()
            j=v[3]
            yield from explore([p for p in pool if fits(p,v)],weight+v[2],
                               ds+([j]if v[2]==2 else []),ts+([j]if v[2]==1 else []))
    pure=[v for v in triples if c.pure(c.B[v[3]])]
    for root in c.R:
        item=(set(root[0]),root[1],1,None)
        yield from explore([v for v in triples if fits(item,v)],1,[],[c.B.index(root)])
    for v in pure:
        b=c.B[v[3]]
        if c.normB(b)==b:
            yield from explore([p for p in pure if fits(p,v)],1,[],[v[3]])
    for r in c.roots:
        yield from explore([v for v in triples+doubles if fits(doubles[r],v)],2,[r],[])
r1=Counter((tuple(sorted(p)),tuple(sorted(q)))for p,q in c.paths(4) if len(p)+len(q)<=10)
r2=Counter(independent_paths())
assert r1==r2
print('all rooted records with multiplicity',sum(r1.values()))
# Derive cycles by walking from each start. Then recursively subtract
# admissible sets of arcs using ordinary sets and no bitwise recursion.
def cycles(path):
    u=path[-1]
    for d in [2,3,4]:
        v=(u+d)%6
        if v==path[0] and len(path)>=3:yield frozenset(zip(path,path[1:]+[v]))
        elif v not in path:yield from cycles(path+[v])
Z={p for i in range(6)for p in cycles([i])}
assert sorted(c.code(p)for p in Z)==c.cycles
def partition(E):
    if not E:return True
    x=max(E)
    return any(partition(E-z)for z in Z if x in z and z<=E)
def unpack(m):return frozenset(divmod(x,6)for x in range(36)if (m>>x)&1)
for m in [2164655116,4345895948,6501631500,12986489880]:assert not partition(unpack(m))
# Reconstruct the arcs from actual edges rather than record numbers.
import audit as a
def arcs(p,flip):
    x,i=p
    if o.axisV(i)==flip:return set(),set()
    at=lambda v:v//6 if flip else v%6
    k=at(x)
    free={((k+d)%6)for d in (2,3,4)}
    outs=free.copy();ins=free.copy()
    for j in o.S[p][0]:
        u,v=o.edges[j]
        if x in (u,v):outs.remove(at(u+v-x))
        else:ins.remove(at(u)+at(v)-k)
    return {(k,b)for b in outs},{(b,k)for b in ins}
from functools import lru_cache
@lru_cache(None)
def check_line(v,flip):
    if len(v)<5:return True
    at=lambda x:x//6 if flip else x%6
    pts={at(x)for x,i in v}
    A,B=map(lambda t:set().union(*t),zip(*(arcs(p,flip) for p in v)))
    return all(x not in pts or y not in pts for x,y in A^B) and partition(A|B)
def lines(Q):
    rows=[[]for i in range(12)]
    for x,i in Q:
        rows[x//6].append((x,i));rows[6+x%6].append((x,i))
    return all(check_line(tuple(sorted(v)),j>=6) for j,v in enumerate(rows))
# Check group actions directly on required edges and every arrow.
for p in c.L:
    x,i=p
    for f,s in product([0,1],[1,-1]):
        tr=lambda y:a.tr(y,s,f,1,5)
        v=(tr(x),(a.sign(i)if s<0 else i)^(8*f))
        assert {tr(t)for t in o.links(*p)}==set(o.links(*v))
        assert {o.edge(tr(y),tr(z))for y,z in o.union([p])}==o.union([v])
counts=Counter()
for (P,T),mult in r2.items():
    Q=c.decompose(P)+[p for j in T for p in c.B[j][1]]
    if not independent(o.core|o.union(Q)):continue
    counts['edges']+=mult
    result=lines(Q)
    assert result==a.lines(Q)
    if result:counts['cycles']+=mult
assert counts==Counter(edges=27262,cycles=25818)
print('independent union and arc tests',sorted(counts.items()))
# Enumerate abstract connected incidence trees as hyperedges glued at
# exactly one old cell. Record non-leaf degrees and partner sizes.
def abstract(n):
    shapes=set()
    def grow(H,V):
        if len(V)==n:
            deg=Counter(x for h in H for x in h)
            shapes.add(tuple(sorted((len(h),sum(deg[x]>1 for x in h))for h in H)))
            return
        for x in V:
            for k in range(1,n+1-len(V)):
                s=set(range(len(V),len(V)+k))
                grow(H+[s|{x}],V|s)
    grow([],{0})
    return shapes
assert abstract(4)=={((4,0),),((2,1),(3,1)),((2,1),)*3,((2,1),(2,1),(2,2))}
assert abstract(5)=={((5,0),),((2,1),(4,1)),((3,1),(3,1)),((2,1),(2,1),(3,1)),
    ((2,1),(2,1),(3,2)),((2,1),(2,2),(3,1)),((2,1),)*4,
    ((2,1),)*3+((2,2),),((2,1),)*2+((2,2),)*2}
print('tree size, incidence profiles',[(n,len(abstract(n)))for n in range(2,7)])
# Directly partition the eleven arcs into nonempty partial permutations.
E=unpack(12985965592)
modes=[]
for k in range(1,7):
    for sub in combinations(sorted(E),k):
        x,y=map(set,zip(*sub))
        if len(x)==k==len(y) and x^y<={1,3} and not any((j,i) in sub for i,j in sub):
            modes.append(frozenset(sub))
def covers(es):
    if not es:yield [];return
    for p in modes:
        if min(es)in p and p<=es:
            for s in covers(es-p):yield [p]+s
D=list(covers(E))
assert len(D)==1 and sum(any(1 in e for e in P) for P in D[0])==3
print('open line, possible colour classes, partitions, colours at 1',len(modes),len(D),3)
# Integer verification of the new two price tables.
from math import comb
types=[(3,5),(4,5),(4,6),(5,5),(5,6),(6,6)]
def inside(n,h):return max(0,2*h-n)
def legal(a,b,h):return h<=min(a,b) and inside(a,h)+inside(b,h)<=comb(h,2)
def test_prices(b,w,T,p,q,L,z,floor):
    legal_count=tight=0
    for i,j,flip,h,k in product(range(6),range(6),range(2),range(1,7),range(1,7)):
        a,c=types[i]
        u,v=types[j][::1-2*flip]
        if not(legal(a,u,h) and legal(c,v,k)):continue
        legal_count+=1
        J=0
        for n,m,d,l in [(a,u,h,k),(c,v,k,h)]:
            J+=2*l*(p[n]*inside(m,d)+p[m]*inside(n,d))
            if n==m==d==6:J+=2*q*d*l
        pay=0 if a==h==u or c==k==v else T[i]+T[j]
        slack=J+pay-(w[i]+w[j])*h*k
        assert slack>=0
        tight+=int(slack==0)
    tops=[];slacks=[]
    for i,(a,c) in enumerate(types):
        B=sum(p[n]*(n-3)+q*(n==6) for n in [a,c])
        tops.append(T[i]*((873 if i==5 else 25*a*c)-b))
        for m in range(27):
            slacks.append(m*(w[i]*(m-1)-B-Fraction(b*T[i],a*c)-L*(2+(i==0)))+28*L-z)
    assert min(slacks)==0 and len(slacks)==162 and legal_count==1259
    M=max(tops)
    assert (floor-1)*M < z*C <= floor*M
    print('degree threshold, legal pairs, tight pairs, cell cases',b+1,legal_count,tight,len(slacks))
    print('excess ceilings',tops,'population',floor,'K at most',(6*z*C-1)//L)
test_prices(40,[168,100,157,81,115,157],[336,472,1026,324,774,1413],
    [0,0,0,0,66,84,49],59,1050,826,203844)
test_prices(41,[6360,3708,6152,3031,4355,6152],[12720,17256,40092,12126,29310,55368],
    [0,0,0,0,2574,3180,1855],2442,40440,12656,79803)
