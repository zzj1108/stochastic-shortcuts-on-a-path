"""Audit all Lean reports and independently check the numerical boundaries."""
from pathlib import Path
import re
from itertools import product
from fractions import Fraction
if not __debug__:raise RuntimeError("Enable assertions")
for filename,report in [("P888.lean","build.log")]:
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
# A separate reconstruction of all 816 records with the original orientation.
from repair import D
s=[]
for j,line in enumerate(Path("seed.txt").read_text().splitlines()):
    r,c,b,k,l,n,m,o=map(int,line.split())
    for t in range(24):
        x=lambda i,h=0:6+25*h+(t+i)%25
        R=[r,x(0),x(b,1)]
        C=[c,x(k),x(l,int(bool(o&1))),x(n,int(not(o&2))),x(m,1)]
        if o&4:R[1],R[2]=R[2],R[1]
        if o&8:
            R[0],C[0]=C[0],R[0]
            R,C=C,R
        assert len(set(R))==len(R) and len(set(C))==len(C)
        s.append((25*j+t,(R[0],C[0]),{R[1],R[-1]},{C[1],C[-1]}))
assert D==s and len(s)==816
print('external neighbour records',len(s))
assert 72*14<1013<=72*15 and 816-15==801
for k,b in enumerate([0,0,0,5,9,18]):
    assert (2628+k-(b+3)//4)//3<=876
C=92625*56**2
assert 28*C==8133216000
assert (28*C)//3==2711072000
for n,m in [(882,22360),(876,22521)]:
    assert (m-1)*3*4*(n-40)*36<28*C<=m*3*4*(n-40)*36
    print("cap",n,"many rectangles",m)
# Second implementation of the one-edge and two-edge tests. Work with
# translated offsets and pairs of common neighbours, not fresh()/conf.
import orders as o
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
assert {turn(node)for node in o.nodes}=={o.nodes[i]for i in o.roots}
assert [sum(1 for i in range(16)if o.dest(o.shift(0,*d),i)==0)
    for d in [(2,0),(4,0),(0,2),(0,4),(3,0),(0,3)]]==[2,2,2,2,4,4]
print('second grid test, signatures and normalization agree')
