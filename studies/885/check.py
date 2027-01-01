"""Audit all Lean reports and independently check the numerical boundaries."""
from pathlib import Path
import re
from itertools import product
from fractions import Fraction
if not __debug__:raise RuntimeError("Enable assertions")
src=Path("P885.lean").read_text()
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
from itertools import combinations,combinations_with_replacement
from collections import Counter
from math import comb
# Each composition represents the multiset of opposing periods.
# 7 is the lower endpoint of the high class. For longer paths
# replace it by max(7,a+1), rejecting a constant forced closure.
hist=Counter()
worst={}
for k in (5,6):
    for a in range(1,56):
        for l in combinations_with_replacement(range(3,8),k):
            periods=[max(a+1,7) if t==7 else t for t in l]
            if min(periods)<=a or (max(periods)==a+1 and 7 not in l) or a==55:continue
            if a==2 and k==6 and l.count(3)>3:continue
            far=a*l.count(7)
            fee=5*int(a==3 and k==6 and l.count(4)==5)
            cost=a*sum(max(1,6-t) for t in l)
            assert cost<=30+far+fee and 5*a*k<=120+6*far
            hist[k]+=1
            if a<7:worst[k,a]=max(worst.get((k,a),0),cost-far-fee)
print("path histograms",sorted(hist.items()))
for k in (5,6):
    print("net maxima k",k,"a=1..6",[worst[k,a] for a in range(1,7)])
    for i,j in combinations(range(k),2):
        damaged={t for t in range(k) if {t,(t+1)%k,(t+2)%k}&{i,j}}
        assert len(damaged)>=4
    # Up to renaming the symbols, enumerate all reverse words.
    def part(w=()):
        if len(w)==k:
            yield w
            return
        for c in range(max(w,default=-1)+2):
            yield from part(w+(c,))
    n=0
    for w in part():
        if len(set(w))==1:continue
        n+=1
        assert sum(w[t]!=w[t-1] for t in range(k))>=2
        for steps in (4,8):
            ok=sum(len({w[(j+t)%k] for t in range(steps)})==1 for j in range(k))
            assert ok<=(k-4 if steps==4 else 0)
    print("nonconstant words",k,n)
# For the doubled triangle, a closing mask without opposite
# entries has at most three ones.
masks=[x for x in product(range(2),repeat=6) if all(x[i]+x[i+3]<=1 for i in range(3))]
assert len(masks)==27 and max(map(sum,masks))==3
# Reconstruct the two weight vectors by counting endpoint types.
w=[];area=[]
for a,b in [(3,5),(4,5),(4,6),(5,5),(5,6),(6,6)]:
    w.append(a*b*sum(max(1,6-y) for x,y in [(a,b),(b,a)] if x>=5))
    area.append(a*b*((a>=5)+(b>=5)))
assert w==[45,40,48,50,60,72] and area==[15,20,24,50,60,72]
print("weights",w,"areas",area)
T,H=2662660000,58094400
gap=6*T-15*15*H
assert gap==2904720000 and gap//3==968240000 and gap//24==121030000
assert (gap+71)//72==40343334 and (gap+72*92625-1)//(72*92625)==436
print("gap",gap,"minimum if R=0",(gap+71)//72)
# Minimize the discrete second moment exactly over each population.
def sq(n,s):
    if n==0:
        assert s==0
        return 0
    q,r=divmod(s,n)
    return (n-r)*q*q+r*(q+1)**2
def residual(m,k,e):
    n=m*k
    return (n*(56+n-k)-2*e-sq(n,2*e)
        -sq(m*(56-k),(m-1)*n-2*e)-sq((57-m)*56,(57-m)*n))
for m,k,b in [(54,4,1089),(54,6,1924),(57,4,1170),(57,6,2074)]:
    assert max(e for e in range(1+k*comb(m,2)) if residual(m,k,e)>=0)==b
    print("m,k,cap,slack at cap and cap+1",m,k,b,residual(m,k,b),residual(m,k,b+1))
assert 56*comb(54,2)-8*1924-2*1089==62566
assert 56*comb(57,2)-8*2074-2*1170==70444
assert 100*62566>88*56*(comb(54,2)-162)
cover=3250*8*2*(2074//6)
assert cover==17940000 and 18*cover<338884000<=19*cover
assert 338884000-cover==320944000
print("leakage 62566 and 70444, captured at most",cover)
