"""Rebuild the bounds with integer coefficient vectors. Python standard library."""
from pathlib import Path
from functools import cache
from math import comb
from fractions import Fraction
import re
from encode import encode
if not __debug__:raise RuntimeError("Enable assertions")
src=Path('P870.lean').read_text()
assert encode() in src
assert not re.search(r'\b(unsafe|partial_fixpoint|admit|axiom|sorry|native_decide)\b',src)
names=re.findall(r'^#print axioms (.+)$',src,re.M)
log=Path('build.log').read_text().splitlines()
assert len(names)==len(set(names))==len(log)==len(re.findall('^theorem ',src,re.M))
for f,l in zip(names,log):
    assert l.startswith("'"+f+"' ")
    if l.endswith('does not depend on any axioms'):continue
    u=l.split('depends on axioms: [')[1].removesuffix(']').split(', ')
    assert set(u)<={'Classical.choice','propext','Quot.sound'}
print('theorem reports',len(names),'short paths',12*(54+55+54))
def mul(x,y):
    z=[0]*(len(x)+len(y)-1)
    for i,v in enumerate(x):
        for j,u in enumerate(y):z[i+j]+=v*u
    return z
def at(v,h):return v[h] if h<len(v) else 0
def power(a,k):return [comb(k,i)*a**i for i in range(k+1)]
def cyc(n):return [n*comb(n-j,j)//(n-j)for j in range(n//2+1)]
def path(n):return [comb(n+1-j,j)for j in range((n+1)//2+1)]
def fit(v,w):return all(at(v,i)==at(w,i)for i in range(55))
def cycleform(n):
    if n==0:return [1]
    if n<3:return [0]
    if n==3:return cyc(3)
    p=4
    z=cyc(p+n%p)
    for _ in range(n//p-1):z=mul(z,cyc(p))
    return z
@cache
def extremes(n):
    if n==0:return [1]
    if n<3:return [0]
    rows=[mul(cyc(i),extremes(n-i)) for i in range(3,n+1)if n-i not in (1,2)]
    op=max
    w=[op(at(v,h) for v in rows) for h in range(n//2+1)]
    assert fit(w,cycleform(n))
    return w
@cache
def upper(n,d):
    if not d:return extremes(n)
    rows=[upper(n,d-1)]+[mul(path(i),upper(n-i,d-1)) for i in range(1,n+1)]
    w=[max(at(v,h) for v in rows)for h in range(min(n,(n+d)//2)+1)]
    if n<=d:q=power(1,n)
    elif n<=d+2:q=mul(power(1,d-1),path(n-d+1))
    else:q=mul(power(1,d),cycleform(n-d))
    assert fit(w,q)
    return w
for n in range(55):
    upper(n,0)
    if n<=51:upper(n,1)
print('cycle and path recurrences checked with coefficient vectors')
print('b cases S M detection lower bound in units of 1/10000')
for b,A,B,C in [
    (16,12214313856,4452682880,9096300544),
    (17,10684047616,4223059456,12815490688),
    (18,7734510080,3311880704,15326716416),
    (19,4606764800,2137673472,15492176128),
    (20,2238356736,1127236352,13135040512),
    (21,876575744,480263168,9232954368),
    (22,271963648,162646528,5289078784),
]:
    N=0
    for c in [0,1]:
        for t in range((51+c)//2+1):
            w=mul(power(2,t),upper(51+c-2*t,1-c))
            assert at(w,b-1)<=A+B*c+C*t
            N+=1
    assert N==53
    S=55*54*A+55*B+comb(55,2)*C
    M=comb(54,b-1)
    R=(b+1)*M-2*S
    assert R>0 and f'test 1 {b} {A} {B} {C}' in src
    assert f'{R} ≤ {b+1}*good' in src and f'{M} ≤ good+x+y' in src
    assert f'add l Event.w ≤ {S}' in src
    loss=Fraction(2*S,(b+1)*M)
    print(b,N,S,M,int((1-loss)*10000))
    if b==19:delta=loss
    if b==20:assert 28*loss<1
mono=Fraction(3*comb(19,3),comb(57,3))
miss=mono+(1-mono)*delta
cap=3250*comb(57,3)*28//10
assert cap==266266000 and mono==Fraction(153,1540)
assert miss<Fraction(67,500) and cap*Fraction(67,500)**10<Fraction(1,2)
print('monochromatic',mono,'miss upper',miss,'expected misses at most',cap*miss**10)
