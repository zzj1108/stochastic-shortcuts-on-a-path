"""Audit all Lean reports and independently check the numerical boundaries."""
from pathlib import Path
import re
from itertools import product
from collections import Counter
if not __debug__:raise RuntimeError("Enable assertions")
src=Path("P877.lean").read_text()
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
# Heavy symbols: K4, cyclic 20, 21, 22-23, 24, 25, 26-35, >=36.
# Relax row links in the double-fifteen case. The common middle
# link has length m. The other variables are described in Five.Half.
# Test every row ledger with w<=35. Then each inner row has total
# <=14 since 10+14+14+8+10=56. The outer rows cost <=18 each.
def opt(n):
    return n==0 or n>=3
def halves(m):
    for a in range(4,11):
        for z in range(7):
            for e in range(7):
                d=a+m+z+e
                if d>14 or d%2 or not opt(z) or not opt(e):continue
                if z+e==0 and (a!=m or a==4):continue
                assert d>=10
                yield a,z,e,d
raw=survive=0
for m in range(4,11):
    for (a,z,e,d),(b,y,f,r) in product(halves(m),repeat=2):
        if d+r>22:continue
        for s,t in product((14,16,18),repeat=2):
            budget=70-10-s-t-d-r
            if budget<10:continue
            for x in range(10):
                g,h=s-5-a-x-y,t-5-b-x-z
                if not all(map(opt,(x,g,h))) or e+f+g+h>budget:continue
                raw+=1
                if d==r==10 and s+t<32:continue
                survive+=1
assert raw and not survive
print("row ledgers w<=35 before and after two fresh columns",raw,survive)
# Light symbols retain both directions. The classes 19 and 20
# denote the complete-link and cyclic twenty, respectively.
lights=[(l,r,3*k) for k in (4,5,6)for l,r in [(3,k),(k,3)]]
alphabet=lights+[(0,0,k)for k in (19,20,21,22,24,25,26,36)]
def legal(a,b):
    l,r=a[1],b[0]
    if l and r:return l==r==4 or l==r==3 and (a[2],b[2])!=(12,12)
    if not l+r:return True
    w=(b if l else a)[2]
    if w<21:return False
    return w>={3:21,4:24,5:25,6:24}[l+r]
def check(w):
    for i,(l,r,v) in enumerate(w):
        if not legal(w[i-1],w[i]):return
        p,q=w[i-1][1],w[(i+1)%5][0]
        if p>=5 and q>=5 and (p!=q or v<36):return
        if v==12:
            d=1 if l==3 else -1
            receiver=w[(i-2*d)%5][2]
            if receiver<22 or w[(i+2*d)%5][2]==12:return
            if w[(i+d)%5][2]==12 and (w[(i-d)%5][2]==21 or w[(i+2*d)%5][2]==21) and receiver<26:return
    price=[]
    for i,(l,r,v) in enumerate(w):
        if v==12:q=100
        elif v in (15,18):
            near=w[(i+(1 if r==3 else -1))%5][2]==12
            q=(65 if near else 90) if v==15 else (58 if near else 76)
        elif v in (25,26):
            m=sum(w[(i+d)%5][2]==15 and w[(i+d)%5][int(d<0)]==5 and w[(i+2*d)%5][2]==12 for d in [-1,1])
            assert m<=1
            q=50-(6 if v==25 else 7)*m
        else:q={19:70,20:60,21:58,22:55,24:50,36:34}[v]
        price.append(q)
    return sum(price)
hist=Counter()
for w in product(alphabet,repeat=5):
    z=check(w)
    if z:hist[z]+=1
    if z and z>366:raise AssertionError((z,w))
print('words',len(alphabet)**5,'accepted in relaxation',sum(hist.values()),'max score, multiplicity',max(hist.items()))
assert max(hist)==366
for u in range(3):assert 6*(65*u+90*(5-u))>=2400
for v in range(4):assert 6*(58*v+76*(6-v))>=2400
for k in (5,6):
    signs=[v for v in product((0,1),repeat=k) if not any(v[i]*v[i-1]for i in range(k))]
    assert max(map(sum,signs))==k//2
    print('short positions',k,'independent selections',len(signs))
for w,p in [(22,13),(23,7)]:assert 54*2*w+2*p>=2400
for w in range(25,36):
    possible=[100*w-(6 if w==25 else 7)*m for m in range(1+(16 if w<=29 else 2*w))]
    print('receiver',w,'relaxed floor',min(possible))
    assert min(possible)>=2400
for f in range(56):
    for b in range(0,56-f,2):
        l=55-b-f
        if 0<l<3:continue
        v=366*b+(250 if l==5 else 270)*l
        assert v+78*f<=19842
        if not f and l==3:
            assert 366*b+182*l==19578 and v==19578+264
        else:assert v<=19578+186*f
for a,c,n in ((19842,-78,480295452),(19578,186,473905068)):
    z=a*58094400
    assert z==2400*n
    print('constant and P coefficient',z,36000+12*c,'zero-parameter cap',n)
assert (480000000*2400-z+263)//264==55408473
print('hits at I >= 480000000 and P=0',55408473)
