"""Rebuild the bounds with integer coefficient vectors. Python standard library."""
from pathlib import Path
from functools import cache
from math import comb
from fractions import Fraction
import re
from encode import encode
if not __debug__:raise RuntimeError("Enable assertions")
src=Path('P869.lean').read_text()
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
print('theorem reports',len(names),'short paths',12*2*55)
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
def cycleform(n,high):
    if n==0:return [1]
    if n<3:return [0]
    if n==3:return cyc(3)
    p=4 if high else 3
    z=cyc(p+n%p)
    for _ in range(n//p-1):z=mul(z,cyc(p))
    return z
@cache
def extremes(n,high):
    if n==0:return [1]
    if n<3:return [0]
    rows=[mul(cyc(i),extremes(n-i,high)) for i in range(3,n+1)if n-i not in (1,2)]
    op=max if high else min
    w=[op(at(v,h) for v in rows) for h in range(n//2+1)]
    assert fit(w,cycleform(n,high))
    return w
@cache
def upper(n,d):
    if not d:return extremes(n,True)
    rows=[upper(n,d-1)]+[mul(path(i),upper(n-i,d-1)) for i in range(1,n+1)]
    w=[max(at(v,h) for v in rows)for h in range(min(n,(n+d)//2)+1)]
    if n<=d:q=power(1,n)
    elif n<=d+2:q=mul(power(1,d-1),path(n-d+1))
    else:q=mul(power(1,d),cycleform(n-d,True))
    assert fit(w,q)
    return w
for n in range(55):
    extremes(n,False)
    for d in range(min(10,(54-n)//2)+1):upper(n,d)
print('cycle and path bounds verified by adjoining all component sizes')
def sq(s,l):
    u=s//l
    return (2*u+1)*s-u*(u+1)*l
def size(b):
    d=b+1
    q=57-b
    for n in range(1,1000):
        assert n*d*56*q>=(q-1)*n*n
        w=sq(n,q)+b*sq(n,56)+n*d*d+sq((q-1-d)*n,56*q-n)
        if w<=(56-d+n)*n:return n
print('b minimum active size, minimum false count')
threshold={}
for b in [16,17,18]:
    n=size(b);threshold[b]=((b+1)*n+1)//2
    print(b,n,threshold[b])
print('k b local survivors collision budget swap budget cases sum average guaranteed percent')
for k,b,A,B,C,pc in [(0,16,41090145024,0,30124494137,19),(4,16,278735456,134632296,205254211,6),
                      (8,17,1778806,1482122,1771672,10),(10,18,161075,194265,242332,17)]:
    cases=0
    for c in range(k+1):
        n=54-3*k+c
        for t in range(n//2+1):
            w=mul(power(2,t),upper(n-2*t,k-c))
            assert at(w,b-k)<=A+B*c+C*t
            cases+=1
    q=57-k
    z=(55-k*k)*(q-1)+k**3*(k-1)//2
    H=28*q*z;R=56*comb(q,2)*k*k;T=1540*comb(q,2)
    M=comb(q,b-k)
    W=H*A+R*B+T*C
    assert W*100<(100-pc)*threshold[b]*M
    print(k,b,H,R,T,cases,W,Fraction(W,M),pc)
p=6586148313
s=2954811960
tight=[]
for t in range(28):
    if t==26:continue
    w=mul(power(2,t),extremes(54-2*t,False))
    assert at(w,16)>=p+s*t
    if at(w,16)==p+s*t:tight.append(t)
assert tight==[0,3]
threshold0=comb(57,2)*1540*(2*p+s)
assert threshold0==39637852567014240
Z=threshold0-684*comb(57,16)
assert (Z+3*s-1)//(3*s)==3695
print('lower line tight at',tight,'root threshold',threshold0,'count at 684',3695)
