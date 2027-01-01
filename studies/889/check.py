"""Audit all Lean reports and independently check the numerical boundaries."""
from pathlib import Path
import re
from itertools import product
from fractions import Fraction
if not __debug__:raise RuntimeError("Enable assertions")
for filename,report in [("P889.lean","build.log")]:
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
for n,m in [(882,22360),(876,22521),(874,22575)]:
    assert (m-1)*3*4*(n-40)*36<28*C<=m*3*4*(n-40)*36
    print("cap",n,"many rectangles",m)
# Second implementation of the one-edge and two-edge tests. Work with
# translated offsets and pairs of common neighbours, not fresh()/conf.
import grid as o
import census as c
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
# doubles and three-site packets per root. The order differs from census.
def independent_paths():
    def fits(a,b):
        return not a[0]&b[0] and all(c.join(p,q)for p in a[1]for q in b[1])
    triples=[(set(v),p,1,i)for i,(v,p)in enumerate(c.B)]
    doubles=[({u[0]for u in p},p,2,i)for i,p in enumerate(o.nodes)]
    def explore(pool,weight,ds,ts):
        if weight>=8:yield tuple(sorted(ds)),tuple(sorted(ts))
        while pool:
            v=pool.pop()
            j=v[3]
            yield from explore([p for p in pool if fits(p,v)],weight+v[2],
                               ds+([j]if v[2]==2 else []),ts+([j]if v[2]==1 else []))
    pure=[v for v in triples if c.pure(c.B[v[3]])]
    for root in c.R:
        item=(set(root[0]),root[1],1,None)
        assert not any(explore([v for v in triples if fits(item,v)],1,[],[]))
    for v in pure:
        b=c.B[v[3]]
        if c.normB(b)==b:
            yield from explore([p for p in pure if fits(p,v)],1,[],[v[3]])
    for r in c.roots:
        yield from explore([v for v in triples+doubles if fits(doubles[r],v)],2,[r],[])
r1=Counter((tuple(sorted(p)),tuple(sorted(q)))for p,q in c.paths())
r2=Counter(independent_paths())
assert r1==r2
print('all rooted records with multiplicity',sum(r1.values()))
# Try a different order on every remaining four-set. Include each legal
# source assignment, even for larger remaining partners, without invoking
# the main packet generator.
def options(rem,pool):
    d={x:[p for p in pool if p[0]==x]for x in rem}
    sites=sorted({p[0]for p in pool}|{o.dest(*p)for p in pool if p[1]<16})
    def rectangle(s):
        return len({x%6 for x in s})*len({x//6 for x in s})==len(s)
    for U in combinations(sites,4):
        for t in product(*[[None]+d[x]for x in U]):
            ps=tuple(p for p in t if p is not None)
            bad=set(U)-{p[0]for p in ps}
            if len(bad)>2 or any(not set(o.links(*p))<=set(U)for p in ps):continue
            if not all(o.relaxed(p,q)for p,q in combinations(ps,2)):continue
            pointing=[p for p in ps if p[1]<16 and o.dest(*p) in bad]
            ok=False
            if not bad:ok=rectangle(U)
            elif len(bad)==2:ok={o.dest(*p)for p in pointing}==bad
            elif len(pointing)==3:ok=True
            else:
                for p in pointing:
                    left=set(U)-{p[0]}
                    if rectangle(left) and all(set(o.links(*q))<=left for q in ps if p!=q):ok=True
            if ok:yield frozenset(U),ps
def solve(rem,items,rec):
    if not rem:
        yield rec
        return
    x=max(rem)
    for S,t in items:
        if x not in S:continue
        if any(not o.relaxed(p,q) for p in t for q in rec):continue
        yield from solve(rem-S,[(s,a)for s,a in items if not s&S],rec+list(t))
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
for m in [4345895948,6501631500]:assert not partition(unpack(m))
def failed_row(rec):
    D=dict(rec)
    for flip,r in product((0,1),range(6)):
        seq=[6*r+j if flip==0 else 6*j+r for j in range(6)]
        if not all(x in D and o.axisV(D[x])!=bool(flip)for x in seq):continue
        E=set()
        for a,x in enumerate(seq):
            used=set()
            for i in o.S[x,D[x]][0]:
                if x in o.edges[i]:
                    y=sum(o.edges[i])-x
                    used.add(y//6 if flip else y%6)
            for d in (2,3,4):
                b=(a+d)%6
                if b not in used:E.add((a,b))
        if not partition(frozenset(E)):return True
    return False
def verify_end():
    counts=Counter()
    for (P,T),mult in r2.items():
        Q=c.decompose(P)+[p for j in T for p in c.B[j][1]]
        if not independent(o.core|o.union(Q)):continue
        rem,pool=c.info(P,T,Q)
        hit={x for x,i in pool}
        for p in pool:hit.update(o.links(*p))
        extra=c.edge4(rem,Q)
        for e in extra:hit.update(e+o.cross(e))
        w=2*len(P)+len(T)-8
        if len(rem-hit)>w:counts['dark']+=mult;continue
        if not extra and all(i>=16 for x,i in pool) and max(c.broken(P,T,Q,pool))>w:
            counts['stripe']+=mult;continue
        assert w==0
        items=list(options(rem,pool))
        sols=list(solve(rem,items,[]))
        if not sols:counts['tiling']+=mult;continue
        assert len(sols)==1 and all(failed_row(Q+s)for s in sols)
        counts['cycle']+=mult
    assert counts==Counter(dark=1604,stripe=1116,tiling=158,cycle=32)
    print('second search outcomes',sorted(counts.items()))
verify_end()
