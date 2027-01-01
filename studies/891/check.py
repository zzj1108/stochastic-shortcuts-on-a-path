"""Audit all Lean reports and independently check the numerical boundaries."""
from pathlib import Path
import re
from itertools import product
from fractions import Fraction
if not __debug__:raise RuntimeError("Enable assertions")
for filename,report in [("P891.lean","build.log")]:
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
from itertools import combinations,permutations
from math import comb
from collections import Counter
def entries(t):
    return [tuple(map(int,row.split(', ')))for row in re.findall(r'=> ⟨([0-9, ]+)⟩',t)]
limits=entries(src.split('def param')[1].split('def entry')[0])
cards=entries(src.split('def entry')[1].split('def a ')[0])
assert len(limits)==7 and len(cards)==18
types=[(3,5),(4,5),(4,6),(5,5),(5,6),(6,6)]
# Check actual cycle orders on one transverse line.
def steps(v):
    return {frozenset([v[i-1],v[i]])for i in range(len(v))}
first=steps(range(6));hist=Counter()
for pi in permutations(range(1,6)):
    if pi[0]>pi[-1]:continue
    second=steps((0,)+pi)
    if first&second:continue
    for triples in combinations(range(6),3):
        value=sum(s<=set(triples)for s in first|second)
        assert value>=2
        hist[value]+=1
print('disjoint second six-cycles, triple histogram',sum(hist.values())//20, sorted(hist.items()))
# In the mixed 3 by 5 and 6 by 6 test only common row triples
# missing every edge of the six-cycle can carry a triangle.
def induced(es,S):return sum(x<=set(S)for x in es)
rows=[t for t in combinations(range(6),3) if not induced(first,t)]
assert rows==[(0,2,4),(1,3,5)]
# Build the actual two sets of diagonal edges. Test triangles and
# squares using adjacency and common neighbours without the gap proof.
def sync(r,c):
    return {frozenset(((r[i-1],c[j-1]),(r[i],c[j])))
            for i,j in product(range(len(r)),range(len(c)))}
F=sync(range(6),range(6))
def short(E):
    N={}
    for x,y in E:
        N.setdefault(x,set()).add(y);N.setdefault(y,set()).add(x)
    seen=set()
    for v,T in N.items():
        for x,y in combinations(T,2):
            z=frozenset([x,y])
            if z in E or z in seen:return True
            seen.add(z)
    return False
total=bad=0
for a in rows:
    for b in combinations(range(6),3):
        for tail in permutations(b[1:]+(6,7)):
            c=b[:1]+tail
            if first&steps(c):continue
            total+=1
            if induced(first,b)==0 and induced(steps(c),b)==1:
                assert short(F|sync(a,c))
                bad+=1
print('mixed placements up to rotation and simultaneous reversal, rejected minimum',total,bad)
assert bad>0
# Derive minima on the individual cycles by exhaustive subsets.
minima={(n,h):min(induced(steps(range(n)),v)for v in combinations(range(n),h))
        for n in range(3,7)for h in range(1,n+1)}
assert all(e==max(0,2*h-n) for (n,h),e in minima.items())
C=92625*3136
for scheme,rho in enumerate([20,8,0]):
    tab=cards[6*scheme:6*scheme+6]
    tau=3*rho//2
    assert 2*tau==3*rho
    assert all(min(t[1:3])>=tau for t in tab)
    assert tab[0][2]-tau>=tab[5][1]==tab[5][2]
    # Repeat both orientations, charging the extra step to the
    # appropriate direction in each separate mixed alternative.
    tested=tight=0
    for i,j,flip,h,k in product(range(6),range(6),range(2),range(1,7),range(1,7)):
        fee=0;partner=True
        for f,l,m in [(0,h,k),(1,k,h)]:
            g=f^flip
            n,u=types[i][f],types[j][g]
            if l>min(n,u) or minima[n,l]+minima[u,l]>comb(l,2):break
            fee+=2*m*(tab[i][1+f]*minima[u,l]+tab[j][1+g]*minima[n,l])
            if l==3:fee+=3*m*rho*((n==6)+(u==6))
            if n==u==l:
                partner=False
                fee+=l*m*(tab[i][3+f]+tab[j][3+g])
        else:
            if partner:fee+=tab[i][5]+tab[j][5]
            ex=[6*tab[5][1],6*(tab[0][2]-tau)] if {i,j}=={0,5} and h==k==3 else [0]
            for extra in ex:
                slack=fee+extra-h*k*(tab[i][0]+tab[j][0])
                assert slack>=0
                tested+=1;tight+=int(slack==0)
    print('scheme, directed price cases including mixed alternatives, tight',scheme,tested,tight)
for j,(b,L,B,U,N,pack,base,R)in enumerate(limits):
    scheme=0 if j<4 else 1 if j<6 else 2
    rho=[20,8,0][scheme]
    tab=cards[6*scheme:6*scheme+6]
    assert b==([40,41,42,43,44,45,36][j])
    slacks=[]
    for i,(a,c) in enumerate(types):
        w,p,s,q,r,T=tab[i]
        for m,g,f in product(range(27),range(2),range(2)):
            if g and a<5 or f and c<5:continue
            cost=p*(a-3)+s*(c-3)+g*q+f*r
            cost+=rho*max(0,m-1)*((a==6 and not g)+(c==6 and not f))
            slack=B+m*((m-1)*w-L*(2+(i==0))-cost-Fraction(b*T,a*c))
            assert slack>=0
            slacks.append(slack)
    assert U==B*3136//L
    gap=28*C-92625*U
    assert N==(gap+71)//72
    assert pack==((N+b+1)//(b+2)if j!=6 else 0)
    assert base==(gap+78*3136-U-1)//(78*3136-U)
    assert R==(6*gap-1)//16
    rates=[b*t[5]//(t[5]+max(u[5]for u in tab))+1 for t in tab]
    print('cut, flags tested, least slack, internal minima',b,len(slacks),str(min(slacks)),rates)
    print('base bound, deficit, deletion floor, stars, bases, period limit',U,gap,N,pack,base,R)
assert (1736*C+7919)//7920==63669116
assert 18*((28*C+71)//72)+63669116==2096973128
print('weighted excess and partner pair floors agree')
