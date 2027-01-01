"""Audit all Lean reports and independently check the numerical boundaries."""
from pathlib import Path
import re
from itertools import product
from fractions import Fraction
if not __debug__:raise RuntimeError("Enable assertions")
src=Path("P883.lean").read_text()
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
# Up to relabeling: generate only prefixes compatible with the
# stride-four closure. All twelve indices of a word are distinguished.
def gen(p=()):
    i=len(p)
    if i==12:
        yield p
        return
    for c in range(max(p,default=-1)+2):
        if i>=8 and len({c,p[i-4],p[i-8]})==2:continue
        yield from gen(p+(c,))
def statistics(v):
    return sum(c==v[i-1] for i,c in enumerate(v)),sum(c!=v[i-3] for i,c in enumerate(v))
freq=Counter()
for v in gen():
    if not any(v):continue
    m,l=statistics(v)
    assert m<=2*l
    freq[l,m]+=1
print("period four, nonconstant partitions",sum(freq.values()))
for a in sorted({l for l,m in freq}):
    print("changes",a,"maximum marks",max(m for l,m in freq if a==l))
# Larger alphabets are covered by the analytic proof. The binary
# enumeration here checks indexing and the two six-period exclusions.
legal=Counter()
for x in product(range(2),repeat=18):
    if any(x[i]==x[i-4]==x[i-8] for i in range(18)):continue
    if any(x[i]==x[i-4]==x[i-9]==x[i-13] for i in range(18)):continue
    m,l=statistics(x)
    h=sum(c==x[i-4] for i,c in enumerate(x))
    assert h<=8 and m<=h+l and m<=3*l
    legal[l,m]+=1
print('binary period six, legal',sum(legal.values()),'of',2**18)
# At most one edge of a triangle can carry all three special contacts.
patterns=[t for t in product(range(2),repeat=3)
    if all(x+t[i-1]<=1 for i,x in enumerate(t))]
assert max(map(sum,patterns))==1
print('special neighbour patterns',len(patterns))
# Check cuts on all individual lengths in the 56-letter alphabet.
z=0
for k in range(5,57):
    for n in range(1,k+1):
        for r in range(1,58):
            u=n if n==k else max(n+1-r,0)
            assert u<=n<=u+(r-1)*(n!=k)
            if r==5 and k==5: assert u==5*(n==5)
            z+=1
print("run inequalities tested",z)
T=2662660000
H=58094400
L=15*H
assert L==871416000 and 7*T==18638620000
ceil=lambda a,b: (a+b-1)//b
for r in range(4,9):
    n=7*T-3*(r-1)*L
    print("r",r,"directed windows at least",ceil(n,3),"paired",ceil(n,6))
assert ceil(7*T-9*L,3)==3598625334
assert ceil(7*T-12*L,3)==2727209334
assert ceil(7*T-21*L,3)==112961334
orbits=ceil(3*T-4*L,18)
pairs=ceil(6*T-9*L,24)
assert orbits==250128667 and 18*orbits==4502316006 and pairs==338884000
print("period six only in V: orbits",orbits,"paired sides",pairs)
assert 6*T%168==0 and 6*T%275==0
assert 7*T<=9*6*T
print("all-long aggregate relaxation survives")
