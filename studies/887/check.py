"""Audit all Lean reports and independently check the numerical boundaries."""
from pathlib import Path
import re
from itertools import product
from fractions import Fraction
if not __debug__:raise RuntimeError("Enable assertions")
for filename,report in [("P886.lean","base.log"),("P887.lean","build.log")]:
    src=Path(filename).read_text()
    assert not re.search(r'\b(unsafe|partial_fixpoint|admit|axiom|sorry|native_decide)\b',src)
    names=re.findall(r'^#print axioms (.+)$',src,re.M)
    log=Path(report).read_text().splitlines()
    decl=re.findall(r'^(?:@\[simp\] )?theorem (\w+)',src,re.M)
    assert len(names)==len(set(names))==len(log)==len(decl)
    for a,n,s in zip(decl,names,log):
        assert a==n.split('.')[-1] and s.startswith("'"+n+"' ")
        if s.endswith('does not depend on any axioms'):continue
        deps=s.split('depends on axioms: [')[1].removesuffix(']').split(', ')
        assert set(deps)<={'Classical.choice','propext','Quot.sound'}
    print("Lean theorem reports",len(log))
from itertools import permutations,combinations
from math import comb,ceil
# Exhaust the internal matching options at a single central cell.
diag={(i,j):((i+1)%6,(j+1)%6) for i,j in product(range(6),repeat=2)}
def short(steps):
    g={x:set() for x in diag}
    for x,y in list(diag.items())+[((0,0),p) for p in steps]:
        g[x].add(y)
        g[y].add(x)
    tri=any(g[x]&g[y] for x in g for y in g[x])
    quad=any(len(g[x]&g[y])>1 for x,y in combinations(g,2))
    return tri,quad
for perm in permutations([2,3,4]):
    assert any(short(list(zip([2,3,4],perm))))
print('permutations ruled out',6)
def inside(n,h):
    return max(0,2*h-n)
# Verify the internal edge count from every actual subset of each cycle.
for n in range(3,7):
    for mask in product([0,1],repeat=n):
        assert inside(n,sum(mask))<=sum(v*mask[i-1] for i,v in enumerate(mask))
for h,k in product(range(1,6),repeat=2):
    r=2*inside(6,h)*k;c=2*inside(6,k)*h
    if h*k>=10:assert r+c>=12
    if h*k>=13:
        if h<=3:assert c>=24
        elif k<=3:assert r>=24
        else:assert r>=16 and c>=16
assert max(x+y+z for x,y,z in product(range(7),repeat=3) if 24*max(x,y)+16*z<=108)==8
assert 216//12==18 and 36*(24+25)//2==882
# No floating point. Evaluate both certificates on all legal size records.
types=[(3,5),(4,5),(4,6),(5,5),(5,6),(6,6)]
def legal(a,b,h):
    return h<=min(a,b) and inside(a,h)+inside(b,h)<=comb(h,2)
def price(t):
    if t==0:
        return [23,15,15,16,16,16],{3:8,4:8,5:8,6:7},{3:0,4:0,5:7,6:2}
    return [30,16,16,16,16,16],{3:0,4:0,5:15,6:6},{3:0,4:0,5:0,6:4}
for t in range(2):
    w,p,q=price(t)
    tested=tight=0
    for i,j,flip,h,k in product(range(6),range(6),range(2),range(1,7),range(1,7)):
        a,b=types[i]
        u,v=types[j][::1-2*flip]
        if not (legal(a,u,h) and legal(b,v,k)):continue
        tested+=1
        cost=0
        for n,m,d,l in [(a,u,h,k),(b,v,k,h)]:
            cost+=2*l*(p[n]*inside(m,d)+p[m]*inside(n,d))
            if n==m==d:cost+=2*q[n]*d*l
        credit=0 if a==h==u or b==k==v else [4*(a*b+u*v),288][t]
        slack=credit+cost-(w[i]+w[j])*h*k
        assert slack>=0
        tight+=int(slack==0)
    print('table',t,'legal records',tested,'tight',tight)
    for i,(a,b) in enumerate(types):
        reserve=p[a]*(a-3)+p[b]*(b-3)+q[a]+q[b]
        val=[161+100*(2+(i==0)),171*(2+(i==0))][t]
        for m in range(27):
            assert m*(val+reserve)<=m*w[i]*(m-1)+[2800,2730][t]
    print('shape and multiplicity tests',6*27)
C=92625*56**2
assert 36*2662660000-54*871416000==168*C
assert 171*28-2730==2058
assert 2058*C==24*24907974000==288*2075664500
assert 3*C//86==10132744 and 86*10132744<3*C<=86*10132745
print('R=0 pair floor',2058*C//288,'last R for degree gate',3*C//86)
assert (168*C-1)//301==162123906
assert 162123906//(260*54)==11547
print("last effective loss",162123906,"sufficient exception cap at R=0",11547)
assert (28*C+3*4*842*36-1)//(3*4*842*36)==22360
print("many rectangles at least",22360)
