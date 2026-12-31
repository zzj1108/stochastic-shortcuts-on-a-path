"""Audit all Lean reports and independently check the numerical boundaries."""
from pathlib import Path
import re
if not __debug__:raise RuntimeError("Enable assertions")
src=Path("P875.lean").read_text()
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
from itertools import product,permutations
from collections import Counter
# Periods at light ends. Heavy types are allowed to have more
# neighbours than in an actual table. 75 denotes the K4 exception.
letters=[(a,b,q) for k,q in [(4,100),(5,80),(6,70)] for a,b in [(3,k),(k,3)]]
letters.extend((0,0,q)for q in [75,60,58,50,48,40,39,37])
def ok(a,b):
    x,y=a[1],b[0]
    if x and y:return x==y and x==4 or x==y==3 and (a[2],b[2])!=(100,100)
    if x==y:return True
    q=a[2]if not x else b[2]
    z=max(x,y)
    if q==75:return False
    if q==60:return False # cannot meet 3, nor a light long end
    return q<={3:58,4:50,5:48,6:50}[z]
hist=Counter()
for w in product(letters,repeat=5):
    if all(ok(a,b) for a,b in zip(w,w[1:]+w[:1])):
        pts=sum(z[2]for z in w)
        assert pts<=408
        if pts==408:hist[tuple(sorted(t[2]for t in w))]+=1
print('words checked',len(letters)**5,'maximizers',sorted(hist.items()))
assert hist
F=range(4)
perms=[p for p in permutations(F)if all(p[p[i]]!=i for i in F)]
assert len(perms)==6
for p in perms:
    others=[q for q in perms if all(p[i]!=q[i] for i in F)]
    assert len(others)==1 and all(others[0][p[i]]==i for i in F)
print('four cycles, disjoint mates each',len(perms),1)
for f in range(56):
 for b in range(0,56-f,2):
    l=55-f-b
    if 0<l<3:continue
    top=408*b+250*l
    assert top<=21966+66*f
    if not f and l==3:
        for j in range(6):
            assert 408*b+3*(40*(5-j)+50*j)==21816+30*j
    else:assert top+166*(f==0 and l>=5)<=21816+216*f
for w in [22,23]:
 for p in range(13 if w==22 else 7,w+1):
    assert 58*2*p+50*(2*w-2*p)>=2400
h=58094400
assert 21966*h==2*638050795200 and 21816*h==2*633693715200
assert 638050795200==1200*531708996
assert 633693715200==1200*528078096
assert 531708996*1000==5740448*92625
assert 528078096*1000==5701248*92625
assert (530000000-528078096)*80==153752320==30750464*5
assert 19296==(2400*15+216*12)//2 and 18396==(2400*15+66*12)//2
print('I floors for positivity, single-base mixing test',531708997,528078097)
print('I = 530000000 and P = 0: visits >= 153752320, distinct pentagons >= 30750464')
assert 21798*h==1266341731200==527642388*2400
assert 527642388*1000==5696544*92625
assert 2400*15+234*12==38808
assert (2400*530000000-21798*h+167)//168==33680172
print("after the three-base test: I >= 527642389 forces local mixing if P = 0")
print("at I = 530000000, P = 0, at least 33680172 distinct pentagons")
# Three tight rows miss columns 0,1,2 respectively. Check both
# choices of the fourth-row triangle and every cyclic orientation.
for choice in product((3,4),repeat=3):
    triples=[[j for j in range(3)if j!=i]+[choice[i]]for i in range(3)]
    for cyc in permutations(range(1,5)):
        seq=(0,)+cyc
        q={frozenset((a,b))for a,b in zip(seq,seq[1:]+seq[:1])}
        assert not all(frozenset(t[:2]) in q for t in triples)
print("gap at 32: 8 choices x 24 five-cycles excluded")
