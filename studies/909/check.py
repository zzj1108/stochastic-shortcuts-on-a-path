"""Standalone arithmetic and construction checks. Python 3.11+, standard library."""
from pathlib import Path
from itertools import product, combinations_with_replacement
from itertools import combinations
from math import comb
from collections import Counter
import ast,re
if not __debug__:raise RuntimeError("Enable assertions")
names="Model Star Repair Costs Joint Sums Frame Pairs Coupled Unique Four Patterns Equality Witness".split()
num=0
for name in names:
    src=Path(name+'.lean').read_text()
    log=Path(name+'.log').read_text().splitlines()
    assert not re.search(r'\b(unsafe|partial_fixpoint|admit|axiom|sorry|native_decide)\b',src)
    declared=re.findall(r'^(?:@\[simp\] )?theorem ([\w.]+)',src,re.M)
    reports=re.findall(r'^#print axioms (.+)$',src,re.M)
    assert len(log)==len(declared)==len(reports)==len(set(reports))
    for n,a,s in zip(declared,reports,log):
        assert a.endswith('.'+n) and s.startswith("'"+a+"' ")
        if not s.endswith('does not depend on any axioms'):
            deps=s.split('depends on axioms: [')[1].removesuffix(']').split(', ')
            assert set(deps)<={'Classical.choice','propext','Quot.sound'}
    print(name,"theorem reports",len(log))
    num+=len(log)
print("Total reports",num)
assert num == 119
assert {p.stem for p in Path('.').glob('*.lean')}==set(names)
# Five support rows and one distinguished row.
for b in range(2):
    for q in range(5):
        if (b+q)%2==0:
            assert b<=q and q*(q-1)<=3*(q-b)
        if (b+q)%2==0 and q<=3:
            assert b*q==b+2*int(q+b==4)
for h in range(24,57,2):
    s=56-h
    if 4*h>3*s:continue
    assert (s,h)==(32,24)
    patterns=[p for p in combinations_with_replacement(range(0,9,2),4) if sum(p)==s]
    assert patterns==[(8,8,8,8)]
    req=sum(a*b for a,b in combinations(patterns[0],2))
    paths=3*28*(s-h)//2
    direct=s//2
    assert (req,paths,direct,req-paths-direct)==(384,336,16,32)
    print("Pairs needed, two-step cap, direct cap, shortfall",req,paths,direct,req-paths-direct)
# Four supported rows, zero permitted on input.
def score(a):return a*(28-a)
def ok(a,b):
    return score(a)-2*a<=score(b) and score(a)+2*b+a<=score(b)+56
seen=0;good=[]
for p in combinations_with_replacement(range(0,57,2),4):
    if sum(p)!=56:continue
    seen+=1
    if all(ok(x,y) and ok(y,x) for x,y in combinations(p,2)):
        good.append(p)
        lo=max(score(x)//2-x for x in p)
        hi=min(score(x)//2 for x in p)
        assert 80<=lo<=hi<=98
        print("Four-row profile",p,"individual bounds for F",lo,hi)
assert seen==249 and good==[(10,10,18,18),(10,14,16,16),(12,12,16,16),(12,14,14,16),(14,14,14,14)]
print("Sorted even quadruples checked",seen)
# All possible five-shift multisets, without restricting row parity.
def dot(i,a):return (i&a).bit_count()%2
classes=Counter()
for v in combinations_with_replacement(range(8),5):
    cuts={j:tuple(t for t in v if dot(j,t)) for j in range(1,8)}
    ms=sorted(map(len,cuts.values()))
    if ms[0]<2 or ms[-1]>=5:continue
    if 0 in v:
        assert ms==[2]*6+[4] and len(set(v))==5
        assert 68+6*76==4*131
        classes['zero']+=1
    elif len(set(v))==4:
        classes['repeat']+=1
        assert ms==[2]*4+[4]*3
        dup=next(t for t in v if v.count(t)==2)
        assert (dup,dup) in cuts.values()
        assert {t for t in v if t!=dup}=={t for w in cuts.values() if len(w)==4 for t in v if t not in w}
        assert 280-3*22-(224-76)//2==140
    else:
        classes['distinct']+=1
        assert ms==[2,2,3,3,3,3,4] and len(set(v))==5
        p=next(j for j,x in cuts.items() if len(x)==4)
        a,=set(v)-set(cuts[p])
        pairs={frozenset(x) for x in cuts.values() if len(x)==2}
        assert pairs=={frozenset([x,x^a]) for x in cuts[p]}
    if 0 not in v:
        for p,w in cuts.items():
            if len(w)!=4:continue
            a,=set(v)-set(w)
            assert sorted(len(x) for x in cuts.values() if a not in x)==[2,2,4]
            masks=[j for j,x in cuts.items() if a in x]
            assert len(masks)==4 and {j^p for j in masks}==set(masks)
            assert all(dot(j,x)+dot(j^p,x)==1 for j in masks for x in w)
print("Surviving multisets by class",dict(classes))
assert classes==dict(zero=7,repeat=28,distinct=21)
floor=min((2*s+2*76+2*((112+s+3)//4*4),s) for s in range(34,57,2))
assert floor==(4*129,34)
print("Joint five-row bound",floor[0]//4)
# The five-row numerical certificate, read from the Lean file.
def read(n):
    return ast.literal_eval(re.search(r'^def '+n+r' := (\[.*\])$',Path('Equality.lean').read_text(),re.M)[1])
v=read('tags');N=read('rows')
assert v==[3,4,5,6,7] and len(N)==5
assert all(len(x)==5 and sum(x)==56 and min(x)>=0 for x in N+list(zip(*N)))
assert sum(56-N[i][i] for i in range(5))==129
t=[]
for j in range(1,8):
    cross=[i for i,x in enumerate(v) if dot(x,j)]
    a=[sum(row[i] for i in cross) for row in N]
    assert all(x%2==0 for x in a)
    if len(cross)==4:assert min(a)>=34
    errors=[56-x if i in cross else x for i,x in enumerate(a)]
    t.append(sum(errors))
    assert t[-1]%4==0 and all(56+errors[i]<=t[-1] for i in cross)
assert t==[68,76,76,68,80,72,76] and sum(t)==516
print("Marginal test costs",t)
S=[[v[j] for j,w in enumerate(r) if w] for r in N]
a,b,c,d=(N[i] for i in (0,1,3,4))
count=0
for x,y,z,w in product(S[0],S[1],S[3],S[4]):
    if x^y^z^w!=3:continue
    count+=1
    assert (x==3)+(w==7)<=(x in [4,6])+(z in [5,7])+2*(z==3)+(w==5)
left=a[0]+d[4]; right=a[1]+a[3]+c[2]+c[4]+2*c[0]+d[2]
assert (count,left,right)==(40,51,47)
print("Allowed local tuples, required count, upper bound",count,left,right)
# Enumerate possible error differences at a client with prediction 3.
forms=[j for j in range(1,8) if dot(3,j)]
reports=set()
for vect in product(range(8),repeat=4):
    fees=[sum(dot(j,x) for x in vect) for j in forms]
    if any(z%2==0 for z in fees) or fees.count(3)>2:continue
    h=vect.count(3); l=4-h-vect.count(0)
    reports.add((h,l,fees.count(3)))
assert reports=={(1,0,0),(0,2,0),(0,3,1),(1,2,2),(0,4,2)}
counts=[]
for a,b,c in product(range(3),repeat=3):
    if a+2*b+2*c!=2:continue
    x=19-b;y=56-x-a-b-c
    assert 2*y+3*a+2*b+4*c==76
    counts.append((x,y,a,b,c))
assert set(counts)=={(19,35,2,0,0),(18,37,0,1,0),(19,36,0,0,1)}
print("Conditional client censuses",counts)
print("No global realization, universal exclusion of 129, or positive Petersen count certified.")
