"""Audit all Lean reports and independently check the numerical boundaries."""
from pathlib import Path
import re
from itertools import product
from fractions import Fraction
if not __debug__:raise RuntimeError("Enable assertions")
src=Path("P884.lean").read_text()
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
from collections import Counter
from itertools import permutations,combinations
from math import comb
# Enumerate every possible short/long core mask and compare local costs.
for x in product([0,1],repeat=6):
    cuts=sum(a!=x[i-1]for i,a in enumerate(x))
    assert cuts>=2*int(len(set(x))>1)
# A nonconstant circular word of length six up to renaming.
def part(w=()):
    if len(w)==6:
        yield w
        return
    for i in range(2+max(w,default=-1)):yield from part(w+(i,))
hist=Counter()
for w in part():
    if not any(w):continue
    # In the six-on-six test only, a five-edge run in the partner
    # is excluded by its period and the absence of a complete mate.
    n=0
    for i in range(6):
        s=w[i:]+w[:i]
        if len(set(s[:4]))==1 and s[-1]!=s[0] and s[4]!=s[0]:n+=1
    assert n<=1
    hist[n]+=1
print("six-word partitions excluding constants",sorted(hist.items()))
# Every six-permutation and every nonzero rotation. A four-slot
# overlap plus commutation implies full agreement.
tested=0
for p in permutations(range(6)):
    for d in range(1,6):
        if all(p[(i+d)%6]==(p[i]+d)%6 for i in range(6)):
            tested+=1
            if all(p[i]==i+1 for i in range(4)):
                assert all(p[i]==(i+1)%6 for i in range(6))
print("commuting permutation and nonzero shift pairs",tested)
# Test support shapes including disconnected ones on six vertices.
pairs=list(combinations(range(6),2))
survive=Counter()
for n in range(1,7):
    for g in combinations(pairs,n):
        deg=Counter(z for e in g for z in e)
        if min(deg.values())<2:continue
        assert n>=3
        if n==3:assert len(deg)==3 and set(deg.values())=={2}
        survive[n]+=1
print("supports on six vertices by size",sorted(survive.items()))
# Exact maxima in the integer relaxation. Large deficits are monotone.
F=8*comb(57,3)
candidates=[]
for d in range(15):
    f=F-d
    for u in range(50):
        if (3*f-u)%2:continue
        if not u and f%3:continue
        if u and u<3:continue
        if not d and u<6:continue
        b=(3*f-u)//2
        y=0 if u==3 or (d==0 and u==6) else u-u%2
        candidates.append((b,12*b+y,d,u))
assert max(x[0] for x in candidates)==351117
assert max(x[1] for x in candidates)==4213404
assert 18*(F-15)<4213404 and 18*F-5*50<4213404
print("root relaxation maximizing (pairs, four steps, deficit, free sides)")
for x in candidates:
    if x[0]==351117 or x[1]==4213404:print(*x)
T,H,n=2662660000,58094400,3250
sites=n*comb(57,2)
assert sites==5187000 and 55*5*H==6*T
assert 5*54*H==15685488000 and 5*52*H==15104544000
assert H==12*4841200
assert n*351117==1141130250 and n*4213404==13693563000
assert sites*247==1281189000 and 2964*sites==15374268000
assert 5*52*H-13693563000==1410981000
assert (6*T-9*15*H)//24==338884000
for p in range(496):
    assert max(12*b+2*((p-2*b)//2) for b in range(p//2+1))<=2964
print("all-period caps",5*54*H,5*52*H)
print("six-on-six caps",2964*sites,n*4213404)
for a,b,c,d,e,f in product(range(2), repeat=6):
    if a^b^c:assert (a^d^e)+(b^d^f)+(c^e^f) in (1,3)
signs=[]
for a,b,c in product(range(19),range(15),range(10)):
    if 3*a+4*b+6*c!=56:continue
    loss=8-c
    neg=(b+c)%2
    assert loss>=neg and (loss!=1 or neg)
    if loss<=2:signs.append((a,b,c,neg))
assert sorted(signs)==[(0,2,8,0),(0,5,6,1),(2,2,7,1),(4,2,6,0)]
assert 3*(F-55)-3==2*351036 and 12*351036==4212432
print("64 sign inputs and pure near-capacity types",sorted(signs))
