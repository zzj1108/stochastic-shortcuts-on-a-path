"""Audit all Lean reports and independently check the numerical boundaries."""
from pathlib import Path
import re
from itertools import product
from collections import Counter
if not __debug__:raise RuntimeError("Enable assertions")
src=Path("P878.lean").read_text()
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
# When a row has 3,3,4, check how many column symbols it uses.
def cycles(n):
    for c in permutations(range(6),n):
        if c[0]==min(c):yield set(zip(c,c[1:]+c[:1]))
def rev(a):return {(j,i)for i,j in a}
a=next(cycles(3))
pool=list(cycles(4))
count=0
for b in cycles(3):
    if a&b:continue
    v=a|b
    c=rev(v)-v
    if c in pool:
        assert len({i for i,j in v|c})==4
        count+=1
print('balanced 334 choices after fixing first triangle on six symbols',count)
assert count>0
for k,w,lo,hi in [(5,15,64,91),(6,18,50,84),(7,21,52,61)]:
    z=[sum(t) for t in product([0,1],repeat=k) if all(not t[i] or not t[i-1] for i in range(k))]
    floor=min(6*(i*lo+(k-i)*hi) for i in z)
    assert floor>=2400
    print('weight',w,'max marks',max(z),'floor',floor)
for w in (22,23):
    for u,v in product(range(4),repeat=2):
        if w==22 and ((u==3 and v>=2)or(v==3 and u>=2)):continue
        assert w*120-60*(u+v)>=2400
for w in range(24,60):
    floor=2*w*(50 if w<=27 else 43 if w<=29 else 40 if w<=35 else 34 if w<=38 else 31)
    if 25<=w<=27:floor-=6*16
    assert floor>=2400
# Keep directions on weights 12,15,18. Symbols for heavy classes
# are lower endpoints. Score the transposition of a given colour.
alphabet=[(l,r,3*k) for k in (4,5,6) for l,r in ((3,k),(k,3))]
alphabet.extend((0,0,k)for k in (20,21,22,24,25,28,30,36,39))
def ok(a,b):
    r,l=a[1],b[0]
    if r and l:return r==l==4 or (r==l==3 and (a[2],b[2])!=(12,12))
    if r+l==0:return True
    return (b if r else a)[2]>={3:21,4:24,5:25,6:24}[r+l]
def score(w):
    for i,(l,r,n) in enumerate(w):
        if not ok(w[i-1],w[i]):return
        u,v=w[i-1][1],w[(i+1)%5][0]
        if min(u,v)>=5 and (u!=v or n<(39 if u==5 else 36)):return
        if n==12:
            j=1 if r==4 else -1
            opposite=w[(i-2*j)%5][2]
            if opposite<22 or w[(i+2*j)%5][2]==12:return
            if w[(i+j)%5][2]==12 and (w[(i-j)%5][2]==21 or w[(i+2*j)%5][2]==21) and opposite<28:return
    total=0
    for i,(l,r,n) in enumerate(w):
        marked=any(w[(i+j)%5][2]==12 and w[(i+j)%5][int(j<0)]==3 for j in (-1,1))
        if n in (25,):
            passed=any(w[(i+j)%5][2]==15 and w[(i+j)%5][int(j<0)]==5 and w[(i+2*j)%5][2]==12 for j in (-1,1))
            total+=44 if passed else 50
        elif marked and n in (15,18,21,22):
            total+={15:64,18:50,21:52,22:50}[n]
        else:total+={12:100,15:91,18:84,20:60,21:61,22:60,24:50,28:43,30:40,36:34,39:31}[n]
    return total
hist=Counter()
by=Counter()
for w in product(alphabet,repeat=5):
    s=score(w)
    if s is None:continue
    hist[s]+=1
    k=sum(n==12 for l,r,n in w)
    by[k]=max(by[k],s)
    assert s<=360,(w,s)
print('five-edge words',len(alphabet)**5,'admissible in relaxation',sum(hist.values()))
print('maximum and count',max(hist.items()),'maxima by number of twelves',sorted(by.items()))
assert max(hist)==360
for f in range(56):
    for b in range(0,56-f,2):
        l=55-b-f
        if 0<l<3:continue
        q=360*b+(250 if l==5 else 300)*l
        assert q+180*f<=19620
        if f==0 and l==3:
            assert q==19380+240 and 360*b+182*l<=19380
        else:assert q<=19380+60*f
for a,c,n in ((19620,-180,474921720),(19380,60,469112280)):
    z=a*58094400
    assert z==2400*n
    print('constant, P coefficient, cap',z,36000+12*c,n)
assert (474000000*2400-z+239)//240==48877200
print('hits at I >= 474000000 and P=0',48877200)
