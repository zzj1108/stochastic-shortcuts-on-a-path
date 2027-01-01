"""Audit all Lean reports and independently check the numerical boundaries."""
from pathlib import Path
import re
from itertools import product
from fractions import Fraction
if not __debug__:raise RuntimeError("Enable assertions")
for filename,report in [("P892.lean","build.log")]:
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
from functools import cache
limits=entries(src.split('def param')[1].split('def entry')[0])
cards=entries(src.split('def entry')[1].split('def a ')[0])
assert len(limits)==6 and len(cards)==72
types=[(3,5),(4,5),(4,6),(5,5),(5,6),(6,6)]
distances=[(2,2),(2,3),(3,2)]
def distance(n,x,y):
    return min((x-y)%n,(y-x)%n)

def marginal(n,h):
    return {tuple(sum(distance(n,x,y)==d for x,y in combinations(L,2)) for d in (1,2,3))
            for L in combinations(range(n),h)}
stored={(int(n),int(h)):set(entries('=> '+s.replace('⟩, ⟨','⟩, => ⟨')))
    for n,h,s in re.findall(r'\| (\d), (\d) => \[([^\]]+)\]',src)}
assert stored=={(n,h):marginal(n,h) for n in range(3,7) for h in range(1,n+1)}
print('All cycle subsets through size six checked. Marginal rows',len(stored))
# Fill entire rows of the contingency table, including non-geometric tables.
def matrices(left,right):
    if not left:
        if not any(right):yield ()
        return
    for row in product(*(range(min(left[0],d)+1)for d in right)):
        if sum(row)!=left[0] or len(left)==3 and row[0]:continue
        for rest in matrices(left[1:],tuple(d-x for d,x in zip(right,row))):
            yield (row,)+rest
def stats(n,M):
    a=M[0][1:]
    b=M[min(n-2,2)-1][1:]
    return a+tuple((1+(n==4))*x for x in b)
def direct(n,m,where):
    return tuple(sum(distance(m,where[x],where[(x+j)%n])==d for x in where
        if (x+j)%n in where) for j in (1,2)for d in (2,3))
@cache
def axes(n,m):
    out=set()
    for h in range(1,min(n,m)+1):
        for u,v in product(stored[n,h],stored[m,h]):
            for M in matrices(u,v):
                P=stats(n,M);Q=stats(m,list(zip(*M)))
                assert sum(P[:2])>=max(0,2*h-n) and sum(Q[:2])>=max(0,2*h-m)
                out.add((h,h==n==m,P,Q))
    # All normalized alignments of two actual cycles, retaining both orientations.
    for h in range(1,min(n,m)+1):
        for L in combinations(range(1,n),h-1):
            for W in permutations(range(1,m),h-1):
                a={0:0,**dict(zip(L,W))}
                b={v:k for k,v in a.items()}
                if any(distance(n,x,y)==distance(m,a[x],a[y])==1 for x,y in combinations(a,2)):continue
                assert (h,h==n==m,direct(n,m,a),direct(m,n,b)) in out
    return sorted(out)
print('Distance profiles',sum(len(axes(n,m))for n,m in product(range(3,7),repeat=2)))
# Materialize pools of unordered pairs and internal routes.
def capacity(n,m):
    cells=list(product(range(n),range(m)))
    def cls(x,y):return distance(n,x[0],y[0]),distance(m,x[1],y[1])
    pools=Counter(cls(x,y) for x,y in combinations(cells,2))
    used=set()
    for x in cells:
        for step in (1,2):
            y=((x[0]+step)%n,(x[1]+step)%m)
            edge=frozenset([x,y])
            assert len(edge)==2 and edge not in used
            used.add(edge)
            pools[cls(x,y)]-=1
    assert min(pools.values())>=0
    return tuple(Fraction(pools[x],n*m) for x in distances)
caps=[capacity(*t)for t in types]
print('Free pairs per cell, columns 22 23 32')
for t,c in zip(types,caps):print(*t,*(str(v)for v in c))
# Check all combinations directly without the fast first-step test.
def fee(p,h,k,r,c,u,v):
    w,a,b,q,s,X,Y,Z,T=p
    slots=2*(k*a*sum(u[:2])+h*b*sum(v[:2]))
    equal=h*k*(r*q+c*s)
    paths=sum(X*u[d]*v[d]+Y*u[d]*v[d+1]+Z*u[d+1]*v[d]for d in (0,2))
    return slots+equal+paths-w*h*k,paths
def up(a,b):return -(-a//b)
for l,(F,n,B,U,N,H,P,A,K) in enumerate(limits):
    assert (F,n)==[(18,53),(18,49),(18,43),(23,46),(18,48),(18,38)][l]
    tab=cards[l*12:l*12+12]
    ct=hard=0
    for i,(a,b)in enumerate(types):
        for j in range(i,6):
            for f in (0,1):
                x,y=types[j][::-1] if f else types[j]
                for (h,r,R,S),(k,c,L,M) in product(axes(a,x),axes(b,y)):
                    for s,t in product((0,1),repeat=2):
                        I=tab[i+6*s];J=tab[j+6*t]
                        d,p=fee(I,h,k,r,c,S,M)
                        e,q=fee(J,k,h,c,r,L,R) if f else fee(J,h,k,r,c,R,L)
                        paid=0 if r or c else min(I[-1],J[-1]) if s and t else I[-1] if s else J[-1] if t else I[-1]+J[-1]
                        assert d+e+paid>=0
                        hard+=d+e+paid<p+q
                        ct+=1
    assert ct==115992
    vals=[]
    for j,(w,p,r,q,s,X,Y,Z,T)in enumerate(tab):
        i=j%6;a,b=types[i]
        low=F if j>=6 else n
        base=(a-3)*p+(b-3)*r+q+s+sum(d*v for d,v in zip(caps[i],(X,Y,Z)))
        for m in range(27):
            vals.append(m*((2+(i==0))*10**6+base+Fraction(low*T,a*b)-(m-1)*w))
    assert max(vals)<=B and U==3136*B//10**6
    g=87808-U
    assert (N,H,P,A,K)==(up(g,72),up(92625*g,72),up(92625*g,72*(n+2)),
                         up(92625*g,244608-U),6*92625*g-1)
    print('cut',l,'pair checks',ct,'need path fees',hard,'cell checks',len(vals),'U',U,'local',N,'global',H,P,A,'K',K)
for chain in [[0,4,2,5],[3,1,2,5],[1,1,2,5]]:
    counts=[];ends=[];removed=0
    for t in chain:
        F,n,_,U,*_=limits[t]
        counts.append(n+1);ends.append(U+72*removed);removed+=n+2
    q=max(ends)
    print('chain',counts,'order',removed,'cuts',ends,'bases',up((87808-q)*92625,244608-q),'K',6*92625*(87808-q)-1)
