"""Audit all Lean reports and independently check the numerical boundaries."""
from pathlib import Path
import re
from itertools import product
from fractions import Fraction
if not __debug__:raise RuntimeError("Enable assertions")
src=Path("P879.lean").read_text()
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
checked=0
for w in range(24,86241):
    # For w>=27 use twice the full cap as a bound on both payments.
    if w>=27:assert 2*w<=7*w-135
    else:
        for u,v in product(range(3),repeat=2):
            if u and w<25 or 10*u+12*v>w:continue
            assert 2*(10*u+3*v)<=7*w-135
    checked+=1
print("receiver weights",checked)
records=[]
for s in range(39,42):
    for a in range(s+1):
        for b in range(s+1-a):
            for E in range((35*s+11)//12,121):
                if 20*a>b*(b-1) or 6*s+b>2*E+a:continue
                if s==39 and 4*b>5*a:continue
                if a==0 and s<=40 and E!=3*s:continue
                rate=Fraction(64*E,3) if not a and s<=40 else 20*E+Fraction(20*a,7)
                assert rate>2400
                records.append((s,a,b,E))
print('small-support relaxation',len(records),'shapes',sorted(set((s,E) for s,a,b,E in records)))
B=92625
T=2662660000
assert 3250*57==2*B and B*86240==3*T
assert (35*43+11)//12==126 and 135*126==7*3*810
assert 2400*154>432*850
assert divmod(T,810)==(3287234,460)
print('component threshold',T//810+1,'reduction',T//760-T//810)
assert [d*(57+d) for d in (7,-8)]==[448,-392]
assert [(-1+(1-d)*(57+d)) for d in (7,-8)]==[-385,440]
for mult in (12,36):
    deg=3 if mult==12 else 4
    assert deg*(deg-1)**2==mult
print('defect coefficients',12,36)
def cap(E):return (440*B*E+85800*E*E)//(3*B)
assert cap(B)==T and cap(0)==0
for I in (93000,95000,100000,110000,120000,150000):
    rest=cap(I-B)//10*10
    print('incidence cap',I,'mass floor',T-rest,'weight floor',86240-(I-B))
assert T-cap(7375)//10*10==2644784040
print('two-cover minimum',2*B)

# Bound T*f(n)/n by testing rational arguments of the capacity function.
n=1000000
def meets(q):
    e=Fraction(n*q,T)
    return 440*B*e+85800*e*e>=3*n*B
assert not meets(4200945) and meets(4200946)
print('conditional incidence minimum at order cap',n,4200946)
