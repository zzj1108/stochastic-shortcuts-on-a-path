"""Audit all Lean reports and independently check the numerical boundaries."""
from pathlib import Path
import re
if not __debug__:raise RuntimeError("Enable assertions")
src=Path("P874.lean").read_text()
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
# Work with actual lengths. Allow either 5 or 6 at a long end.
letters=[(3,i) for i in (4,5,6)]+[(i,3)for i in (4,5,6)]+[(0,0),(-1,-1)]
def legal(a,b):
    x,y=a[1],b[0]
    if min(x,y)>0:return x==y and x!=5 and x!=6 and (a,b)!=((4,3),(3,4))
    if max(x,y)>3:return min(x,y)==-1
    return True
stat=Counter()
for word in product(letters,repeat=5):
    if not all(legal(a,b)for a,b in zip(word,word[1:]+word[:1])):continue
    w=[i*j if i>0 else 20-4*i for i,j in word]
    q=w.count(12)
    score=sum({12:10,15:8,18:8,20:6,24:5}[x]for x in w)
    assert score<=41 and q<=3
    stat[q,score]+=1
print('valid oriented words / actual periods',sum(stat.values()))
print('twelves, score -> multiplicity',sorted(stat.items()))
assert max(t for q,t in stat)==41
obs=[]
for fixed in range(56):
    for short in range(0,56-fixed,2):
        long=55-fixed-short
        if long in (1,2):continue
        r=41*short+30*long+8*fixed
        assert r<=2222
        if r==2222:obs.append((fixed,short,long))
print('equality in label budget (fixed, paired, long)',obs)
assert obs==[(0,52,3),(1,54,0)]
shapes=set()
for m in range(3,7):
 for n in range(m,7):
    for w in range(3*n,20):
        if n==6 and (m,w)!=(3,18):continue
        if m==n==5:continue
        if m<=4 and n<=5 and (w!=m*n or m>=n):continue
        shapes.add((m,n,w))
assert shapes=={(3,4,12),(3,5,15),(3,6,18)}
print('light shapes after geometric reductions',sorted(shapes))
T=2662660000
edges=3250*57//2
H=edges*56**2//5
assert H==58094400 and 5*55*H==6*T
assert 2222*H==129085756800
assert T//760+1==3503501 and 2222*H//240+1==537857321
assert 2222*H*75==240*edges*435512
assert 41*T+200*edges==109187585000
assert 2222*H+240*edges==129107986800
def roundup(a,b):return (a+10*b-1)//(10*b)*10
assert roundup(200*154,41)==760
assert roundup(18*126,3)==760
assert roundup(20*114,3)==760
print('component floors',760,760,760)
for i in (edges,500000000,537857320):
 b=min(T,(109187585000-200*i)//41,(129107986800-240*i)//30)//10*10
 print('P=0, I, upper bound for one open component',i,b)
