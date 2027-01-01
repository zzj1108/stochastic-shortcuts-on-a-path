"""Audit all Lean reports and independently check the numerical boundaries."""
from pathlib import Path
import re
from itertools import product
from fractions import Fraction
if not __debug__:raise RuntimeError("Enable assertions")
src=Path("P882.lean").read_text()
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
# These are the twelve rooted words up to reversal, in manuscript order.
a = {
"100000":(-4,-4,-4), "100001":(-3,-3,-2), "100010":(-4,-1,0),
"100011":(-5,-2,-2), "100100":(0,0,0), "100101":(3,1,0),
"100110":(3,2,1), "100111":(0,0,0), "101001":(0,0,0),
"101101":(5,2,1), "110001":(-2,-2,0), "110011":(1,0,-1)}
def word(t):
    v=''.join(map(str,t))
    return min(v,v[0]+v[:0:-1])
def price(t):
    x,y,z=a[word(t)]
    return x,y,z,9*(t[2]+t[4])-8
def total(words):
    vs=[price(t)for t in words]
    return tuple(sum(t[i]for t in vs)for i in range(4))
def rot(x,j):return x[j:]+x[:j]
def name(x):return ''.join(map(str,min(rot(u,i)for u in (x,x[::-1])for i in range(6))))
states=list(product(range(2),repeat=6))
types={};pairs=0
for h in states:
    if max(sum(h[::2]),sum(h[1::2]))==3:continue
    m=sum(h)
    v=total(rot(h,i)for i in range(6) if h[i])
    u=6-m
    b=sum((1-h[i])*(1-h[i-1]) for i in range(6))
    need=(4*u+12-18*b,4*u-9*b,4*u-6-5*b,24-10*u)
    assert all(x<=y for x,y in zip(need,v))
    assert types.setdefault(name(h),(u,b,v))==(u,b,v)
    pairs+=1
print('legal masks',pairs)
for h,(u,b,v) in sorted(types.items()):print('state',h,'u',u,'a',b,'scores',*v)
# Exhaust cyclic words directly, independently of the Lean potential.
words=list(product(range(2),repeat=9))
top=[-1000]*4;freq=Counter()
for s,t in product(words,repeat=2):
    if any(s[i]*s[(i+2)%9] or t[i]*t[(i+1)%9]*s[(i+2)%9] or
           t[i]*t[i-1]*t[i-2]*t[i-3] for i in range(9)):continue
    freq[sum(s)]+=1
    v=total((1,t[i],s[(i+3)%9],s[(i+2)%9],s[(i+1)%9],t[(i+1)%9])for i in range(9))
    assert max(v)<=0
    top=list(map(max,top,v))
print('cyclic binary pairs tested',len(words)**2,'admissible',sum(freq.values()),'by child count',sorted(freq.items()))
print('coordinate maxima',*top)
assert top==[0,0,0,0]
T=2662660000
H=58094400
L=15*H
assert 6*T==275*H and L==871416000
assert 12*T==5*6390384000
assert 6*T==5*3195192000==10*1597596000
assert 9*1420085333 < 2*6390384000 <= 9*1420085334
v=8*(T-L)//5
assert 5*v==8*(T-L) and Fraction(v,T)==Fraction(296,275)
assert v==2865990400 and (T-L+8)//9==199027112
assert 15*199027112==2985406680
print('P=0 floors U, A, S',12*T//5,6*T//5,3*T//5)
print('P=0, minimum L: V floor',v,'ratio',Fraction(v,T))
print('if all tail orbits have period five: count at least',(T-L+8)//9)
# A relaxation witness with no short claw positions, no 44 pairs.
N=T
U=V=A=6*T
B=J=0
assert V%168==0 and 6*T%275==0
assert 2*U+6*N<=9*A and 4*U<=9*A and 4*U<=6*N+5*A
assert 8*N<=8*6*T+5*V and 3*U<=6*N+7*B+4*V
print('aggregate relaxation passes all-long totals, no graph inferred')
