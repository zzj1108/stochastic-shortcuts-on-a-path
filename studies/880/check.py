"""Audit all Lean reports and independently check the numerical boundaries."""
from pathlib import Path
import re
from itertools import product
from fractions import Fraction
if not __debug__:raise RuntimeError("Enable assertions")
src=Path("P880.lean").read_text()
assert not re.search(r'\b(unsafe|partial_fixpoint|admit|axiom|sorry|native_decide)\b',src)
names=re.findall(r'^#print axioms (.+)$',src,re.M)
log=Path("build.log").read_text().splitlines()
decl=re.findall(r'^(?:@\[simp\] )?theorem (\w+)',src,re.M)
assert len(names)==len(set(names))==len(log)==len(decl)
for a,n,s in zip(decl,names,log):
    assert a==n.split('.')[-1] and s.startswith("'"+n+"' ")
    if s.endswith('does not depend on any axioms'):continue
    deps=s.split('depends on axioms: [')[1].removesuffix(']').split(', ')
    assert set(deps)<={'Classical.choice','propext','Quot.sound'}
print("Lean theorem reports",len(log))
from itertools import product
B=92625
T=2662660000
D=86240
assert 3*T==B*D and 57*D==4915680
# Shared supports for closed components. Build Petersen as the graph
# on two-subsets of a five-set, adjacency by disjointness.
from itertools import combinations
v=list(map(set,combinations(range(5),2)))
a=[{j for j in range(10) if not s&v[j]} for s in v]
es=[(i,j)for i,j in combinations(range(10),2) if j in a[i]]
assert len(es)==15
def rel(e,f):
    if e==f:return 0
    if set(e)&set(f):return 1
    return 2 if any(y in a[x]for x in e for y in f) else 3
legs=[{e for e in es if x not in e and set(e)&a[x]}for x in range(10)]
cores=[{e for e in es if x not in e and set(e).isdisjoint(a[x])}for x in range(10)]
for e,f in product(es,repeat=2):
    assert sum(e in t and f in t for t in legs)==[4,1,1,4][rel(e,f)]
    assert sum(e in c for c in cores)==4
print('closed component: all 225 ordered edge pairs')
for x,y,z in product(range(2),repeat=3):
    assert 4*(x+y+z)<=5+3*(x*y+y*z+z*x)
assert 1034880==12*D and 14747040==3*57*D
assert 1034880-6*3*1540==1007160
assert (1034880-1000000+13)//14==2492
assert [17440-6*s for s in (1540,55,1)]==[8200,17110,17434]
print('outside budget 1000000: one omission 2492, two 8200 17110 17434')
print('third smallest weight floor',(1007160-1000000+11)//12)
print('no copies: all edge loads at least',(1034880-1000000+11)//12)
sizes=[1,112,6272,D]
cc=[2*D,3080,55,2]
ct=[0,3080,110,0]
tt=[2*D,1540,55,4]
assert sum(sizes)==B
for vec in (cc,ct,tt):assert sum(x*y for x,y in zip(sizes,vec))==12*D
G=[9*x+48*y+64*z for x,y,z in zip(cc,ct,tt)]
assert G==[12591040,274120,9295,274]
for l,r in [(112,125220480),(62,32473980),(47,21059280),(-2,12061116)]:
    l2=l*l-112-55*l
    t=[1,l,l2,(B if l==112 else 0)-1-l-l2]
    assert sum(x*y for x,y in zip(G,t))==r
    print('line eigenvalue',l,'Gram eigenvalue',r)
assert Fraction(32473980,125220480)==Fraction(639,2464)
assert 1897280==D*22 and B*1897280**2==T*125220480
def ceil10(a,b):return (a+10*b-1)//(10*b)*10
def loss(m):return ceil10(2464*T*m,639*B+1825*m)
for m in (1,10,100,1000,5000,10000,20000,50000):
    r=B-m
    prior=ceil10(3*B*T-440*r*B-85800*r*r,3*B)
    print('missing',m,'previous',prior,'new',loss(m))
assert loss(10000)==847238720
for m,h in ((1000,1),(10000,10),(10000,7)):
    U=m*(B-m)
    R=B*2*m*h-114*m*m
    L=(125220480*m*m+12061116*U+318951*R)//B
    bound=ceil10((1897280*m)**2,L)
    print('degree cap',h,'missing',m,'loss',bound)
    if h==10:assert bound==1346601810
for delta in (1000000,10000000,100000000):
    m=(639*B*delta)//(2464*T-1825*delta)
    assert loss(m)<=delta<loss(m+1)
    print('outside',delta,'spectral cap on omitted edges',m)
