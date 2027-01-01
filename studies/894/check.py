"""Audit all Lean reports and independently check the numerical boundaries."""
from pathlib import Path
import re
from itertools import product
from fractions import Fraction
if not __debug__:raise RuntimeError("Enable assertions")
for filename,report in [("P894.lean","build.log")]:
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
limits=entries('=> '+src.split('def param')[1].split('def entry')[0].split(':=')[-1].strip())
cards=entries(src.split('def entry')[1].split('def a ')[0])
assert len(limits)==1 and len(cards)==12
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
def fee(p,h,k,r,c,u,v,cross):
    w,w2,a,b,q,s,X,Y,Z,T=p
    if cross:w=w2
    slots=2*(k*a*sum(u[:2])+h*b*sum(v[:2]))
    equal=h*k*(r*q+c*s)
    paths=sum(X*u[d]*v[d]+Y*u[d]*v[d+1]+Z*u[d+1]*v[d]for d in (0,2))
    return slots+equal+paths-w*h*k,paths
def up(a,b):return -(-a//b)
from math import lcm
W=lcm(*range(1,26))
assert W==26771144400
for a in range(6,27):
    for n in range(a-3,a):
        assert n*(W//n)==W and 6*(W//n)<=2*W and W//n<=W//(a-3)
assert limits==[(9,667814,109706)]
quotas=[[int(v) for v in r.split(', ')]for r in re.findall(r'\| [0-9]+ => \[([0-9, ]+)\]\[i.val',src)]
assert len(quotas)==27 and all(len(q)==6 for q in quotas)
# Use exact rational weights. Retain every admissible number of internal partner steps.
def entry(m,i):
    a,b=types[i]
    w,v,p,r,q,s,x,y,z,t=cards[i]
    assert w==t==0
    options=[]
    for u,c,h in product(range(2),range(2),range(3)):
        if u+c>max(0,m-1) or 2*(u+c)+h>max(0,2*m-2):continue
        if 2*u+h>a-3 or 2*c+h>b-3:continue
        if m>=6:
            f=2-Fraction(h,m-3)
        else:
            f=Fraction(max(0,2*m-2)-2*u-2*c-h,max(3,m-1))
        assert (W*f).denominator==1
        slots=p*(2*u+h)+r*(2*c+h)+q*u+s*c
        corr=110000*(3*(u+c)-4) if m==3 else 0
        options.append(10**6*f+slots+corr)
    return min(options)
for m,i in product(range(27),range(6)):
    v=entry(m,i)
    assert quotas[m][i]<=v<quotas[m][i]+1
print('162 quotas agree with exact rational minima')
# The physical row and column partitions on three named objects.
patterns=[]
for x in product(range(3),repeat=3):
    if len(set(x))>=2:patterns.append({(i,j)for i,j in combinations(range(3),2)if x[i]==x[j]})
assert max(2*len(a|b) for a,b in product(patterns,repeat=2))==4
print('Three-object nonpartner counts checked, including ties')
for l,(threshold,rate,gain)in enumerate(limits):
    tab=cards[l*12:l*12+12]
    ct=hard=0
    for i,(a,b)in enumerate(types):
        for j in range(i,6):
            for f in (0,1):
                x,y=types[j][::-1] if f else types[j]
                for (h,r,R,S),(k,c,L,M) in product(axes(a,x),axes(b,y)):
                    for s,t in product((0,1),repeat=2):
                        I=tab[i+6*s];J=tab[j+6*t]
                        d,p=fee(I,h,k,r,c,S,M,s!=t)
                        e,q=fee(J,k,h,c,r,L,R,s!=t) if f else fee(J,h,k,r,c,R,L,s!=t)
                        paid=0 if r or c else min(I[-1],J[-1]) if s and t else I[-1] if s else J[-1] if t else I[-1]+J[-1]
                        assert d+e+paid>=0
                        hard+=d+e+paid<p+q
                        ct+=1
    assert ct==115992
    print('scheme',l,'pair tests',ct,'need path fees',hard)
    def capacity_cost(i):
        a,b=types[i%6]
        w,v,p,r,q,s,X,Y,Z,T=tab[i]
        if i<6:assert T==w==0
        return (a-3)*p+(b-3)*r+q+s+sum(c*u for c,u in zip(caps[i%6],(X,Y,Z)))+Fraction(18*T,a*b)
    costs=list(map(capacity_cost,range(12)))
    def score(m,i):return quotas[m][i]
    def value(i,m,n):
        own,other=(m,n) if i<6 else (n,m)
        return rate*(2+(i%6==0))+costs[i]-(own-1)*tab[i][0]-other*tab[i][1]-(score(m,i) if i<6 else 0)
    hist=[]
    for m in range(27):
        for n in range(27-m):
            # Maximize within each class independently, using exact fractions.
            I=[value(i,m,n)for i in range(6)]
            F=[value(i,m,n)for i in range(6,12)]
            b=28*rate-gain-2000000*min(m,threshold)
            assert m*max(I)+n*max(F)<=b
            hist.extend(b-m*x-n*y for x in I for y in F)
    assert min(hist)>=0 and len(hist)==13608
    def mixed(n):return comb(n,2)-n//2
    assert all(mixed(n+1)>=mixed(n) for n in range(52))
    ratio=min(Fraction(mixed(2*u-1),u-threshold) for u in range(threshold+1,27))
    assert ratio==64 and mixed(19)==162
    U=3136*(28*rate-gain)//rate
    basecount=up(92625*(87808-U),244608-U)
    assert (U,basecount)==(87292,304)
    print('cell tests',len(hist),'least slack',min(hist),'factor',ratio,'U',U,'bases',basecount)
    for C,D in [(3136,87293),(3136,87350),(3136,87638),(3136,87808),(290472000,8133216000)]:
        x=rate*(D-28*C)+C*gain
        E=up(x,2000000)
        print('D',D,'excess',E,'sites',up(E,26-threshold),'pairs',E*ratio,'deletions',up(x,72*rate))
    assert E==15933261 and up(E,17)==937251 and E*ratio==1019728704
    K=6*92625*(87808-U)
    assert (K,up(K,16),up(K,54),6*gain*C)==(286767000,17922938,5310500,191199127392000)
    print('No dense base, required cost',K)
# Enumerate all possible cover counts by degree for small overloaded covers.
for d in range(7):
    assert 4*max(d-3,0)<=mixed(d)
    for pairs in range(d//2+1):
        owners=[i for i in range(pairs) for _ in (0,1)]+list(range(pairs,d-pairs))
        assert sum(x!=y for x,y in combinations(owners,2))>=mixed(d)
for s in range(19):
    for a,b,c in product(range(s+1),repeat=3):
        if a+b+c>s or 3*s+a+2*b+3*c<=54:continue
        assert s+a+b+c>=19
        assert 12*s+4*a+8*b+12*c>=220
print('Split matching and crowding bounds checked')
# Check the six-row internal chord obstruction directly in the torus.
base={frozenset([(i,j),((i+1)%6,(j+1)%6)])for i,j in product(range(6),repeat=2)}
def valid(extra):
    adj={p:set()for p in product(range(6),repeat=2)}
    for p,q in base|extra:
        adj[p].add(q);adj[q].add(p)
    return all(len(adj[p]&adj[q])<=int(q not in adj[p]) for p,q in combinations(adj,2))
assert all(not valid({frozenset([(0,0),(i+2,j)])for i,j in enumerate(order)})for order in permutations([2,3,4]))
# Independent small test of matching versus cover with all 3 by 4 bipartite graphs.
for mask in range(4096):
    rows=[(mask>>(4*i))&15 for i in range(3)]
    match={0}
    for row in rows:
        match |= {u|1<<i for u in match for i in range(4) if (row&~u)>>i&1}
    cover=min(v.bit_count()+sum(bool(row&~v)for row in rows) for v in range(16))
    assert max(u.bit_count()for u in match)==cover
print('4096 bipartite matching checks passed')
rem=20
charges=[]
for leaves in (41,42,44,39):
    U=80077 if leaves>39 else 76604
    charges.append(U+72*rem)
    rem+=leaves+1
assert rem==190 and max(charges)==87637
print('Avoid 20 rectangles, thresholds',charges,'total',rem)
assert up(171*92625,244608-87637)==101
print('All checks passed')
