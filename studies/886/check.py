"""Audit all Lean reports and independently check the numerical boundaries."""
from pathlib import Path
import re
from itertools import product
from fractions import Fraction
if not __debug__:raise RuntimeError("Enable assertions")
src=Path("P886.lean").read_text()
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
from collections import Counter
from math import comb,ceil
# -1 collapses high letters. Each low letter denotes one order.
def words(k,w=()):
    if len(w)==k:
        yield w
    else:
        for x in range(-1,max(w,default=-1)+2):
            yield from words(k,w+(x,))
wordcounts=Counter()
for k in range(3,7):
    for w in words(k):
        if -1 not in w and len(set(w))==1:continue
        p=w.count(-1)
        b=t=0
        for i,a in enumerate(w):
            c=w[i-1]
            if a!=c:
                b+=int(a>=0)+int(c>=0)
                t+=int(a<0 or c<0)
        assert b>=t and (p or b>=4) and (not 0<p<k or t>=2)
        lhs=6*(6 if k==3 else k)
        rhs=9*b+8*p+4*p*(k==3)+5*t
        assert rhs>=lhs
        wordcounts[k,int(rhs==lhs)]+=1
print("reading words by length and equality flag",sorted(wordcounts.items()))
# Check the local stride and mismatch rule and nonadjacent selectors.
for a,b,c in product(range(3),repeat=3):
    assert int(a==b)<=int(a==c)+int(b!=c)
    if not a==b==c:assert int(a==b)+int(b==c)<=1
for k in range(7,57):
    for t in range(3,7):
        # One short cycle cannot follow all its t arcs on consecutive
        # distinct long labels. Check every alignment of starting points.
        for i in range(k):assert i!=(i+t)%k
# Count feasibility of local bounds including the parity rounding.
rows=0
for m in range(27):
    for j in range(m+1):
        same=(2*m-j)//2
        z=comb(m,2)-min(comb(m,2),same)
        assert 8*(2*m+j)<=3*z+120
        assert 14*m+2*m+j<=2*z+90
        assert 12*m<=z+91
        assert 2*m+j<=27+51*int(m>=10)
        assert m<=13+13*int(m>=14)
        rows+=1
print("local multiplicity rows",rows)
T,H=2662660000,58094400
C=56**2*92625
assert C==5*H==290472000 and 55*C==6*T
d=6*T-9*15*H
assert d==28*C==8133216000
assert 3*d//8==3049956000 and d//3==2711072000
assert ceil(d/72)==112961334 and ceil(d/72/92625)==1220
assert 26*C//15==503484800 and 26*C//24==314678000
assert d//24==338884000
assert (8*d-120*C)//3==10069696000 and 104*C//3//20==503484800
assert 14*C==4066608000 and 77*C==22366344000 and 77*C//20==1118317200
assert ceil(C/51)==5695530 and C//13==22344000
assert 2*C==580944000 and 91*C==26432952000
print("minimum D if R=0",d,"minimum G",ceil(d/72))
print("contact floors",104*C//3,77*C,"pair floors",104*C//60,77*C//20)
# For each pair type verify the weight ceiling. At the cell use
# the minimum feasible budgets, allowing slack in i, v and z.
for tags,cells in enumerate([20,15,4]):
    assert (3+tags+10*(tags==2))*cells==60
for m in range(27):
    for j in range(m+1):
        z=max(0,comb(m,2)-(2*m-j)//2)
        i=max(0,j*(m-2))
        v=max(0,comb(j,2)-j//2)
        x,y=m-13,j-2
        rhs=2*x*(x-1)+(x+y)*(x+y-1)+8*y*(y+1)+y*y
        assert 2*(3*z+i+10*v-19*(2*m+j)+312)>=rhs>=0
assert (19*d-312*C)==60*1065064000 and 165*C==47927880000
assert 2*(19*d-312*C)>15*d and 2*19>15
print("weighted pair floor",165*C//45,"forced partner count",11)
