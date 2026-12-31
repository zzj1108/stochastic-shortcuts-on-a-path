"""Audit all Lean reports and independently check the numerical boundaries."""
from pathlib import Path
import re
if not __debug__:raise RuntimeError("Enable assertions")
src=Path("P873.lean").read_text()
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
from itertools import permutations,combinations
from collections import Counter
from math import comb
def arcs(k):
    return frozenset(zip(k,k[1:]+k[:1]))
def flip(c):return frozenset((v,u)for u,v in c)
S=[arcs(t)for n in (3,4,5)for t in permutations(range(5),n)if t[0]==min(t)]
assert len(S)==74 and len(set(S))==74
hist=Counter()
for a,b in permutations(S,2):
    if a&b:continue
    c=flip(a|b)-(a|b)
    if c in S and not c&(a|b):
        hist[tuple(sorted(map(len,[a,b,c])))]+=1
assert hist=={(3,3,4):360,(3,4,5):720,(4,4,4):120}
print('ordered stars on five labels',sorted(hist.items()))
# No three arc-disjoint directed Hamilton cycles on four points.
Z=[arcs(t)for t in permutations(range(4))if t[0]==0]
assert all(len(a|b|c)<12 for a,b,c in combinations(Z,3))
# Check all numerical boundaries without relying on Lean evaluation.
for m in range(3,57):
    for n in range(m,57):
        for w in range(18):
            if w<3*n:continue
            if m==n and m<=4:continue
            if n<=5 and m<=4 and w!=m*n:continue
            if m==n==5:continue
            assert (m,n,w)in [(3,4,12),(3,5,15)]
for a in range(58):
    for b in range(58):
        if a+b<36:continue
        for e in range(105):
            if e<5*a or 2*e<5*a+6*b:continue
            assert a+b<40 and 5*a>7*(2*e-5*a-6*b)
for s in range(53,76):
    assert 2*(4*s+60+24)>590
for m in range(4,57):
    for hot in range(m+1):
        if m==4 and hot:continue
        for w in range(12,37):
            if m==5 and hot>=4 and w!=30:continue
            for o in range(2*w//3+1):
                if 2*o+6*m<=2*w+2*hot:assert 120+9*o<=10*w
N=3250*57//2*(56*56*55//2)//3
assert divmod(N,600)==(4437766,400)
assert 10*86240-9*3136==834176 and divmod(834176,120)==(6951,56)
print('global and edge thresholds',N//600+1,834176//120+1)
print('all bounds passed')
