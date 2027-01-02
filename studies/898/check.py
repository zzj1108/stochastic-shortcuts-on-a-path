"""Audit all Lean reports and independently check the numerical boundaries."""
from pathlib import Path
import re
from itertools import product
from fractions import Fraction
if not __debug__:raise RuntimeError("Enable assertions")
for filename,report in [("P898.lean","build.log")]:
    src=Path('Base898.lean').read_text()+Path(filename).read_text()
    assert not re.search(r'\b(unsafe|partial_fixpoint|admit|axiom|sorry|native_decide)\b',src)
    names=re.findall(r'^#print axioms (.+)$',src,re.M)
    log=Path(report).read_text().splitlines()
    decl=re.findall(r'^(?:@\[simp\] )?theorem ([\w.]+)',src,re.M)
    assert len(names)==len(set(names))==len(log)==len(decl)
    for a,n,s in zip(decl,names,log):
        assert n.endswith('.'+a) and s.startswith("'"+n+"' ")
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
limits=entries('=> ⟨'+src.split('def param')[1].split('def entry')[0].split('⟨')[1])
bridge=[list(map(int,x.split(', ')))for x in re.findall(r'=> \[([0-9, ]+)\]',src.split('def bridge')[1].split('def tariff')[0])]
assert len(bridge)==6 and all(len(x)==6 for x in bridge)
cards=entries(src.split('def entry')[1].split('def a ')[0])
assert len(limits)==1 and len(cards)==12 and cards[6][1]==2*cards[6][0]
types=[(3,5),(4,5),(4,6),(5,5),(5,6),(6,6)]
distances=[(2,2),(2,3),(3,2)]
def distance(n,x,y):
    return min((x-y)%n,(y-x)%n)

def marginal(n,h):
    return {tuple(sum(distance(n,x,y)==d for x,y in combinations(L,2)) for d in (1,2,3))
            for L in combinations(range(n),h)}
stored={(int(n),int(h)):set(entries('=> '+s.replace('⟩, ⟨','⟩, => ⟨')))
    for n,h,s in re.findall(r'\| (\d), (\d) => \[([^\]]+)\]',src.split('def quota')[0])}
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
    w,w2,a,b,q,s,X,Y,Z,T=p
    slots=2*(k*a*sum(u[:2])+h*b*sum(v[:2]))
    equal=h*k*(r*q+c*s)
    paths=sum(X*u[d]*v[d]+Y*u[d]*v[d+1]+Z*u[d+1]*v[d]for d in (0,2))
    return slots+equal+paths,paths
def up(a,b):return -(-a//b)
from math import lcm
W=lcm(*range(1,26))
assert W==26771144400
for m in range(2,27):
    for a in range(3,7):
        for n in range(max(0,m-3),m):
            div=max(a,m-1) if m<=7 else max(6,n)
            assert W%div==0 and n*(W//div)<=W and a*(W//div)<=W
            if m>7:assert div>=max(6,m-3)
assert limits==[(8,861195,1797175)]
quotas={(t=='true',int(m)):list(map(int,r.split(', ')))for t,m,r in re.findall(r'\| (true|false), (\d+) => \[([0-9, ]+)\]\[i.val',src)}
assert len(quotas)==54 and all(len(q)==6 for q in quotas.values())
rates={(int(m),int(k)):(int(a),int(b))for m,k,a,b in re.findall(r'\| (\d+), (\d+) => \((\d+), (\d+)\)',src)}
assert len(rates)==54
mu=246030
def mode(m,n,c):return 0 if n+c==0 else 1
def entry(dry,m,i):
    a,b=types[i]
    w,v,p,r,q,s,x,y,z,t=cards[i]
    assert w==t==0
    options=[]
    for u,c,h in product(range(2),range(2),range(3)):
        if u+c>max(0,m-1) or 2*(u+c)+h>max(0,2*m-2):continue
        if 2*u+h>a-3 or 2*c+h>b-3:continue
        n=max(0,m-1-u-c)
        if m<=7:
            f=Fraction(2*n-h,max(a,m-1))
        else:
            f=Fraction(2*n,max(6,n))-Fraction(h,max(6,m-3))
        assert (W*f).denominator==1
        slots=p*(2*u+h)+r*(2*c+h)+q*u+s*c
        if dry:slots=(a-3)*p+(b-3)*r+q+s+int(sum(t*val for t,val in zip(caps[i],(x,y,z))))
        options.append(10**6*f+slots)
    return min(options)
for t,m,i in product((False,True),range(27),range(6)):
    v=entry(t,m,i)
    assert quotas[t,m][i]<=v<quotas[t,m][i]+1
print('324 quotas agree with exact rational minima')
tests=0
for (m,k),(a,b) in rates.items():
    for h in range(m+1):
        opts=[Fraction(2*n,max(3,n)) for n in range(max(0,h-2),max(1,h))]
        assert all((W*u).denominator==1 for u in opts)
        floor=h*min(opts)
        assert floor==Fraction(2*h*min(3,max(0,h-2)),3)
        assert a*h+b*(m-h)+mu*min(2*h,16)<=10000000*m+mu*floor
        tests+=1
print('Rebate checks for realized modes',tests)
# Each used distance class has the same number of available incidences at every cell.
for (n,m),pool in zip(types,caps):
    V=list(product(range(n),range(m)))
    for i,j in V:
        own={((i+k)%n,(j+k)%m)for k in (-2,-1,1,2)}
        free=Counter((distance(n,i,a),distance(m,j,b)) for a,b in V if (a,b) not in own)
        assert all(free[t]==2*cap for t,cap in zip(distances,pool))
print('Per-cell unused distance degrees verified')
def tariff(u,v):
    i,j=sorted((u,v))
    if j<6:return 0
    if i<6:return bridge[i][j-6]
    if i==6:return cards[j][1]
    return cards[i][0]+cards[j][0]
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
                        d,p=fee(I,h,k,r,c,S,M)
                        e,q=fee(J,k,h,c,r,L,R) if f else fee(J,h,k,r,c,R,L)
                        paid=0 if r or c else min(I[-1],J[-1]) if s and t else I[-1] if s else J[-1] if t else I[-1]+J[-1]
                        paid-=tariff(i+6*s,j+6*t)*h*k
                        assert d+e+paid>=0,(i,j,s,t,h,k)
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
    def score(m,n,c,i):return quotas[n+c==0,m][i]+rates[m,mode(m,n,c)][int(i!=0)]-10000000
    # Build the three classes from individual rectangle occurrences. Evaluate
    # the demand directly by counting unordered meetings within and across classes.
    charges=[rate*(2+(i%6==0))+costs[i]for i in range(12)]
    hist=[]
    for m in range(27):
        for n in range(27-m):
            for c in range(27-m-n):
                for i,j in product(range(6),range(7,12)):
                    count=[(i,m),(j,n),(6,c)]
                    bill=sum(comb(x,2)*tariff(t,t)for t,x in count)
                    bill+=sum(x*y*tariff(t,r)for (t,x),(r,y) in combinations(count,2))
                    value=sum(charges[t]*x for t,x in count)-m*score(m,n,c,i)
                    slack=28*rate-gain-2000000*min(m,threshold)+bill-value
                    assert slack>=0,(m,n,c,i,j,slack)
                    hist.append(slack)
    assert len(hist)==109620
    # Check the reduction on arbitrary multisets up to six members.
    from itertools import combinations_with_replacement
    cases=0
    for r in range(7):
        for items in combinations_with_replacement(range(12),r):
            m=sum(t<6 for t in items);c=items.count(6);n=r-c-m
            actual=sum(charges[t]-(score(m,n,c,t)if t<6 else 0)for t in items)
            actual-=sum(tariff(t,u)for t,u in combinations(items,2))
            pure=max(m*(charges[i]-score(m,n,c,i))+n*charges[j]+c*charges[6]
                -m*(n*tariff(i,j)+c*tariff(i,6))-n*c*tariff(j,6)
                -comb(n,2)*tariff(j,j)-comb(c,2)*tariff(6,6)
                for i in range(6)for j in range(7,12))
            assert actual<=pure
            cases+=1
    print('Mixed multisets through six',cases)
    def mixed(n):return comb(n,2)-n//2
    assert all(mixed(n+1)>=mixed(n) for n in range(52))
    ratio=min(Fraction(mixed(2*u-1),u-threshold) for u in range(threshold+1,27))
    assert ratio==56 and mixed(17)==128 and mixed(19)==162
    U=3136*(28*rate-gain)//rate
    basecount=up(92625*(87808-U),244608-U)
    assert (U,basecount)==(81263,3712)
    print('cell tests',len(hist),'least slack',min(hist),'factor',ratio,'U',U,'bases',basecount)
    unit=1000000+mu
    for D,sites,packs in [(81264,1,1),(82066,16,98),(82336,21,131),(84802,68,432),(85072,74,465),(87808,126,799)]:
        v=rate*(D-28*3136)+3136*gain
        E=up(v,2*unit)
        assert (up(E,18),up(v*3,17*unit))==(sites,packs)
        print('D',D,'excess',E,'sites',sites,'packs',packs,'mixed floor',E*ratio)
    for deleted,ban,cut in [(38,56,86917),(76,2,86840),(76,3,86892)]:
        assert cut==72*deleted+(3136*(28*rate-gain)+36*ban*unit)//rate+1
    K=6*92625*(87808-U)
    assert K==3637383750
    print('No 17-batch anywhere, required cost',K)
for q,count in [(81263,3712),(84801,1743),(86916,524),(87537,160),(87764,26)]:
    assert up(92625*(87808-q),244608-q)==count
    print('Strict floor',q,'bases',count)
for a,b,c in product(range(10,20),range(10,20),range(9,18)):
    used=a+b+c+55
    assert 84<=used<=110
    assert 87538-72*(38+a+b)>=82066
for x in range(84,111):
    for ends,D in [([123-x,13,12,39],87538),([123-x,15,14,39],87765)]:
        used=x
        for n in ends:
            assert 0<n<=39 and 76604+72*used<D
            used+=n+1
        assert used=={87538:191,87765:195}[D]
print('900 sender combinations and 54 star reservations checked')
# Upper bound on how often an unowned edge can occur, using actual sets of colours.
opts=[]
for pattern in product([0,1],repeat=6):
    x,y=({i for i in range(3)if block[i]} for block in (pattern[:3],pattern[3:]))
    u=sum((len(x.intersection(S))==1 and y.isdisjoint(S)) or
          (len(y.intersection(S))==1 and x.isdisjoint(S)) for S in combinations(range(3),2))
    opts.append(u)
assert max(opts)==2
print('Fresh-edge masks with 0/1/2 uses',*(opts.count(i)for i in range(3)))
cnt=0
for a,b in product(range(27),repeat=2):
    if a+b>26:continue
    for x,y in product(range(2),repeat=2):
        if 2*x>a or 2*y>b:continue
        paid=2*b*x*(2-y)+2*a*y*(2-x)+int(a*b>0 and not x and not y)
        pair=2*b*x*(1-y)+2*a*y*(1-x)+int(a*b>0 and not x and not y)
        assert paid<=2*a*b and pair<=a*b
        cnt+=1
print('Local charge profiles',cnt)
assert 18*15+2*16*15==750 and 750//2==375
# Test the reversed paths against the two-subset model of Petersen.
edges={frozenset((u,v)) for i in range(5) for u,v in
       [(i,(i+1)%5),(i,i+5),(i+5,(i+2)%5+5)]}
L=list(map(frozenset,combinations(range(5),2)))
def assign(seq):
    if len(seq)==10:return seq
    for s in L:
        if s not in seq and all((frozenset((j,len(seq))) in edges)==t.isdisjoint(s)for j,t in enumerate(seq)):
            ans=assign(seq+[s])
            if ans:return ans
assert len(edges)==15 and assign([])
print('Reversed route graph identified with KG(5,2)')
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
    # Delete a maximum matching, recheck the optimum by brute force.
    for cols in product(range(5),repeat=3):
        if len(set(cols)-{4})!=sum(c<4 for c in cols):continue
        if any(c<4 and not (row>>c)&1 for row,c in zip(rows,cols)):continue
        if sum(c<4 for c in cols)!=cover:continue
        remaining=[row&~(1<<c)for row,c in zip(rows,cols)]
        rec=min(v.bit_count()+sum(bool(row&~v)for row in remaining) for v in range(16))
        assert rec<=cover
print('4096 bipartite matching checks passed')
print('All checks passed')
