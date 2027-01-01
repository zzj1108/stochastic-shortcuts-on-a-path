"""Audit all Lean reports and independently check the numerical boundaries."""
from pathlib import Path
import re
from itertools import product
from fractions import Fraction
if not __debug__:raise RuntimeError("Enable assertions")
src=Path("P881.lean").read_text()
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
a = {"100000":(-12,-8),"100001":(-16,-12),"100010":(0,0),
     "100011":(-3,0),"100100":(0,0),"100101":(0,-4),
     "100110":(1,-2),"100111":(5,0),"101001":(-4,0),
     "101101":(0,1),"110001":(-13,-10),"110011":(0,4)}
def word(t):
    v=''.join(map(str,t))
    return min(v,v[0]+v[:0:-1])
def price(t):
    x,y=a[word(t)]
    return x,y,9*(t[2]+t[4])-8
def total(words):
    vs=[price(t)for t in words]
    return tuple(sum(t[i]for t in vs)for i in range(3))
def rot(x,j):return x[j:]+x[:j]
def name(x):return ''.join(map(str,min(rot(u,i)for u in (x,x[::-1])for i in range(6))))
states=list(product(range(2),repeat=6))
types={};pairs=0
for h in states:
    if max(sum(h[::2]),sum(h[1::2]))==3:continue
    m=sum(h)
    v=total(rot(h,i)for i in range(6) if h[i])
    low=7
    for g in states:
        if any(h[i] and h[(i+1)%6] and
              (not g[i] or not (g[i-1] or g[(i+1)%6]) or
               (h[(i+2)%6] and not (g[i-1] or g[(i+2)%6])))for i in range(6)):continue
        l=sum(g);low=min(low,l);pairs+=1
        assert 29*m-58-16*l<=v[0] and 18*m-52-4*l<=v[1] and 10*m-36<=v[2]
    assert types.setdefault(name(h),(low,v))==(low,v)
print('compatible state masks',pairs)
for h,(l,v) in sorted(types.items()):print('state',h,'minimum long',l,'scores',*v)
# Exhaust cyclic words directly, independently of the Lean potential.
words=list(product(range(2),repeat=9))
top=[-1000]*3;freq=Counter()
for s,t in product(words,repeat=2):
    if any(s[i]*s[(i+2)%9] or t[i]*t[(i+1)%9]*s[(i+2)%9] or
           t[i]*t[i-1]*t[i-2]*t[i-3] for i in range(9)):continue
    freq[sum(s)]+=1
    v=total((1,t[i],s[(i+3)%9],s[(i+2)%9],s[(i+1)%9],t[(i+1)%9])for i in range(9))
    assert max(v)<=0
    top=list(map(max,top,v))
print('cyclic binary pairs tested',len(words)**2,'admissible',sum(freq.values()),'by child count',sorted(freq.items()))
print('coordinate maxima',*top)
assert top==[0,0,0]
T=2662660000
H=58094400
assert 6*T==275*H
assert 12*T//5==6390384000
u=15*H
F=Fraction
ceiling=(154+101*F(6,10))*T-F(101,10)*u
penalty=(154+101*F(6,10))*10-F(101,10)*180
assert ceiling==562605534400 and penalty==328
assert divmod(ceiling,261)==(2155576760,40)
A=(58*T+16*u)//261
assert A==645122360 and 6*T-9*A==10169858760
assert 2*T//5==1065064000
print('odd minimum for P zero',u,'combined numerator',ceiling,'penalty',penalty)
print('A+B cap',ceiling//261,'remainder',ceiling%261)
print('minimum odd branch: A cap',A,'U floor',6*T-9*A)
# Equality in the rounded bound forces all pentagons extremal.
assert ceiling-101<261*(ceiling//261)
