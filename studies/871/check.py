"""Audit all Lean reports and independently check the numerical boundaries."""
from pathlib import Path
import re
if not __debug__:raise RuntimeError("Enable assertions")
src=Path("P871.lean").read_text()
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
possible=[]
for h in range(1,112):
    for d in range(58):
        k=57-d
        if d*d+d>h+56:continue
        assert d<=12 and 4*4<k
        for m in range(4,k):
            if d*d+d+2*m+m*(k-m)<=h+56:
                possible.append((h,d,k,m))
assert possible==[(111,1,56,55)]
print("arithmetic survivors (h,d,k,m)",possible)
def minimum_square(s,n):
    if n==0:return 0 if s==0 else 10**10
    a,b=divmod(s,n)
    return a*a*(n-b)+(a+1)**2*b
for r,bound in [(29,741),(18,356),(17,324)]:
    top=112*(112+56)
    t=112*57
    v=112*r
    for n in range(bound+1):
        assert v*3250>n*t
        # For fixed n the least sum of squares is nondecreasing beyond the balanced split.
        test=minimum_square(v,n)+minimum_square(t-v,3250-n)
        assert (test<=top)==(n==bound)
    print("r, first admissible size for moment test, square total",r,bound,test)
for m in range(113):
    assert 9*m<=m*m+20 and 11*m<=m*m+30 and 3*m<=m*m+2
for k in range(58):
    n=max(0,708-32*k)
    assert 896*max(0,29-k)<=6164+28*n
    if n:assert 896*max(0,29-k)>6164+28*(n-1)
print("all integer bounds checked")
