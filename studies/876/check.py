"""Audit all Lean reports and independently check the numerical boundaries."""
from pathlib import Path
import re
if not __debug__:raise RuntimeError("Enable assertions")
src=Path("P876.lean").read_text()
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
from itertools import product
from collections import Counter
# Heavy symbols stand for complete-link 20, cyclic 20, unmarked
# 21..23, 24, nonexceptional 25..35 and >=36, respectively.
lights=[(l,r,p) for k,p in [(4,100),(5,80),(6,70)] for l,r in [(3,k),(k,3)]]
alphabet=lights+[(0,0,t)for t in (75,60,58,50,59,34)]
def legal(A,B):
    y,x=A[1],B[0]
    if x and y:return x==y==4 or x==y==3 and (A[2],B[2])!=(100,100)
    if not x+y:return True
    t=A[2] if not y else B[2]
    return t not in (75,60) and (max(x,y)==3 or t!=58) and (max(x,y)!=5 or t!=50)
# All indices are cyclic. Check both forbidden positions independently.
def prices(w):
    s=[]
    for i,(l,r,p) in enumerate(w):
        j=(i+1)%5
        if not legal(w[i],w[j]):return
        if p==100:
            cut=(i-1,i+2) if r==4 else (i+1,i-2)
            if any(w[q%5][2]==100 for q in cut):return
        if p==59:
            p=58-sum({5:12,6:2}.get(t,0) for t in (w[i-1][1],w[j][0]))
        s.append(p)
    return s
hist=Counter()
for w in product(alphabet,repeat=5):
    s=prices(w)
    if not s:continue
    assert s.count(100)<=2
    assert sum(s)<=394
    if sum(s)==394:hist[tuple(sorted(s))]+=1
assert hist
print('checked words',len(alphabet)**5,'maximal scores',sorted(hist.items()))
for w in range(25,36):
    # u,v count sources from both ends, b counts degree-two labels.
    ends=[(u,v) for u in range(4) for v in range(3) if 10*u+12*v<=w]
    costs=[]
    for (u,v),(r,s) in product(ends,repeat=2):
        for b in range(0,2*w+1,2):
            if b<max(10*u+12*v,10*r+12*s):continue
            if u+r>0 and b//2+(2*w-b)//3<25:continue
            costs.append(50*2*w+8*b-120*(u+r)-24*(v+s))
    assert min(costs)>=2400
    print('receiver',w,'relaxed floor',min(costs))
for f in range(56):
 for b in range(0,56-f,2):
    l=55-b-f
    if 0<l<3:continue
    s=394*b+250*l
    assert s<=21238+38*f
    if not f and l==3:
        for t in product([0,1],repeat=5):
            if any(t[k-1]*t[k] for k in range(5)):continue
            assert 394*b+3*(34*5+6*sum(t))<=21034
        assert s<=21034+204
    else:assert s<=21034+242*f
for q,c,k,cap in [(21238,38,36456,514087028),(21034,242,38904,509149004)]:
    z=q*58094400
    assert 36000+12*c==k and z//2400==cap
    print('constant',z,'coefficient of P',k,'P=0 and M=0 cap' if c==242 else 'P=0 cap',cap)
assert (2400*512000000-z+203)//204==33541130
print('at 512000000 without Petersen: hits at least',33541130)
print('pure separation rounded bound',next(n for n in range(0,4000,10) if 60*114<=12*2*n//5))
