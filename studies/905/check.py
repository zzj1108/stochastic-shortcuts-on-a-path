"""Audit all Lean reports and independently check the numerical boundaries."""
from pathlib import Path
import re
from itertools import product
if not __debug__:raise RuntimeError("Enable assertions")
for filename,report in [("P904.lean","base.log"),("P905.lean","build.log"),("Bridge.lean","bridge.log")]:
    src=Path(filename).read_text()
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
    print("Lean theorem reports",filename,len(log))
from itertools import combinations
from collections import Counter
from math import comb
from random import Random

def sign(p):
    assert set(p)==set(p.values())
    done=set()
    odd=len(p)
    for a in p:
        if a not in done:
            odd+=1
            b=a
            while b not in done:
                done.add(b)
                b=p[b]
            assert b==a
    return odd%2

def idx(f,L,R):
    dest={b:i for i,b in enumerate(R)}
    return {i:dest[f[a]] for i,a in enumerate(L)}

def inverse(f):
    g={v:k for k,v in f.items()}
    assert len(f)==len(g)
    return g

def prod(fs):
    p={x:x for x in fs[0]}
    for g in fs:p={i:g[j]for i,j in p.items()}
    return p

def one(s):
    assert len(s)==1
    return next(iter(s))

def matching(N,L,R):
    f={a:one(N[a].intersection(R))for a in L}
    assert len(inverse(f))==len(R)
    return f

def small(d):
    N=[set() for _ in range(d*d+1)]
    def edge(a,b):
        N[a].add(b)
        N[b].add(a)
    if d==3:
        for j in range(5):
            edge(j,(j+1)%5)
            edge(5+j,5+(j+2)%5)
            edge(j,5+j)
    else:
        for i,j in product(range(5),repeat=2):
            edge(5*i+j,5*i+(j+1)%5)
            edge(25+5*i+j,25+5*i+(j+2)%5)
            for k in range(5):edge(5*i+j,25+5*k+(i*k+j)%5)
    for v,L in enumerate(N):
        assert v not in L and len(L)==d
        for a in range(v):assert len(N[a]&L)==int(a not in L)
    return N

def cycles(N):
    for v,L in enumerate(N):
        for a,b in combinations(sorted(L),2):
            if min(a,b)<v:continue
            for i,j in matching(N,N[a]-{v},N[b]-{v}).items():
                if min(i,j)>v:yield (v,a,i,j,b)

def board(V,rows,D,actual=None,diagonal=True):
    # V has the five outer alphabets. Each D[i] goes from i-1 to i+1.
    n=len(V[0])
    assert len(rows)==n*(n-1)
    order=[{v:k for k,v in enumerate(g)}for g in V]
    B=[{(t[i-1],t[i])for t in rows}for i in range(5)]
    assert all(len(b)==len(rows)for b in B)
    gaps=[]
    for i in range(5):
        m={x:one({y for y in V[i] if (x,y) not in B[i]}) for x in V[i-1]}
        assert len(inverse(m))==n
        gaps.append(m)
    if diagonal:
        for i in range(5):
            assert gaps[i]==prod([inverse(D[(i-2)%5]),inverse(D[(i+1)%5])])
            holes=set(D[i].items())
            assert holes.isdisjoint({(t[i-1],t[(i+1)%5]) for t in rows})
    spiral=prod([D[i] for i in [1,3,0,2,4]])
    z=sign(spiral)
    P=[]
    ks=[]
    for i in range(5):
        a,b,c=V[i-1],V[i],V[(i+1)%5]
        f={x:{} for x in b}
        for t in rows:f[t[i]][t[i-1]]=t[(i+1)%5]
        prev=inverse(gaps[i])
        step={}
        odds=0
        for x in b:
            lo=prev[x]
            hi=gaps[(i+1)%5][x]
            assert lo not in f[x] and hi not in f[x].values()
            completed=dict(f[x]);completed[lo]=hi
            assert set(completed)==set(a) and set(completed.values())==set(c)
            full=dict(f[x]);full[lo]=None;full[None]=hi
            tr=dict(D[i]);tr[None]=None
            g=prod([full,inverse(tr)])
            if actual is not None:assert actual(i,x)==g
            odds+=sign(g)
            assert sign(g)!=sign(prod([completed,inverse(D[i])]))
            for y,w in completed.items():
                step[n*order[i-1][y]+order[i][x]]=n*order[i][x]+order[(i+1)%5][w]
        assert sign(step)==(comb(n,2)+odds+n+n*sign(idx(D[i],a,c)))%2
        P.append(step)
        ks.append(odds%2)
    lap=prod(P)
    for x,y in B[0]:
        t=n*order[-1][x]+order[0][y]
        assert lap[t]==t
    holeMap=prod(gaps)
    for x,y in gaps[0].items():
        w=holeMap[x]
        assert lap[n*order[-1][x]+order[0][y]]==n*order[-1][w]+order[0][gaps[0][w]]
    assert sign(holeMap)==sign(lap)==0
    assert sum(ks)%2==(z+1+comb(n,2))%2
    return z,sum(ks)

for d in (3,7):
    N=small(d)
    tests=Counter()
    for C in cycles(N):
        V=[sorted(N[v]-set(C))for v in C]
        U=set(range(len(N)))-set(C)-set().union(*V)
        rows=[tuple(one(N[v].intersection(g)) for g in V)for v in sorted(U)]
        D=[matching(N,V[i-1],V[(i+1)%5])for i in range(5)]
        def triple(i,x):
            a=N[C[i-1]]-{C[i]}
            b=N[x]-{C[i]}
            c=N[C[(i+1)%5]]-{C[i]}
            g=prod([matching(N,a,b),matching(N,b,c),matching(N,c,a)])
            extra=C[(i-2)%5]
            return {None if y==extra else y:None if z==extra else z for y,z in g.items()}
        tests[board(V,rows,D,triple)]+=1
    assert sum(tests.values())==(d*d+1)*d*(d-1)**2//10
    print('Actual graph, degree, pentagons, (turn bit, odd table count)',d,sum(tests.values()),dict(tests))

rng=Random(905)
V=[list(range(55)) for i in range(5)]
rows=[tuple((x+i*y)%55 for i in range(5)) for x in range(55) for y in range(1,55)]
D=[dict(enumerate(range(55))) for _ in range(5)]
print('Order 55 affine array, consistent holes',board(V,rows,D))
# Auxiliary sign checks only. Random reference maps need not match the omitted
# diagonals of the affine array. They test the sign computation in both parities.
out=Counter()
for _ in range(32):
    for a in V:rng.shuffle(a)
    D=[dict(enumerate(rng.sample(range(55),55)))for i in range(5)]
    out[board(V,rows,D,diagonal=False)]+=1
assert {z for z,k in out}=={0,1}
print('Order 55 independent reference maps, sign test only',dict(sorted(out.items())))

# Compute the pairs of marked roots by walking around actual small graphs.
def geometry(d):
    N=small(d)
    pent=list(cycles(N))
    angles=[(i,v,w) for i,L in enumerate(N)for v,w in combinations(sorted(L),2)]
    for trial in range(26):
        marked=set()
        for i,x,y in angles:
            if rng.randrange(25)<trial:marked.add((i,x,y))
        def read(i,x,y):return int((i,min(x,y),max(x,y))in marked)
        adj=far=0
        for C in pent:
            k=[read(C[i],C[i-1],C[(i+1)%5])for i in range(5)]
            adj+=sum(2*k[i]*k[i-1]for i in range(5))
            far+=sum(2*k[i]*k[i-2]for i in range(5))
        M={(i,x):sum(read(i,x,y)for y in L if y!=x)for i,L in enumerate(N)for x in L}
        assert adj==sum(w*M[x,i]for (i,x),w in M.items())
        hits=0
        for i,L in enumerate(N):
            V=set(range(len(N)))-L-{i}
            B={x for x in V if read(one(N[x]&L),i,x)}
            r={x:len(N[x]&B)for x in V}
            w=len(B)
            D=sum(M[j,i]**2 for j in L)
            a=sum(r[x] for x in B)
            assert sum(r.values())==(d-1)*w
            assert sum(v*v for v in r.values())+a+D==(d-1)*w+w*w
            assert w*w<=d*D
            hits+=a
        assert far==hits
    print('Overlap and common-neighbour tests, degree and selections',d,26)
for d in (3,7):geometry(d)

# All small root markings, with the fourth-branch transfers checked directly.
n=6
edges=list(combinations(range(n),2))
tri=list(combinations(range(n),3))
for mask in range(1<<len(edges)):
    M={e for i,e in enumerate(edges) if mask>>i&1}
    even=[t for t in tri if sum(e in M for e in combinations(t,2))%2==0]
    hits=Counter(e for t in even for e in combinations(t,2))
    assert all(sum(hits[e] for e in combinations(t,2))>=n for t in even)
    assert sum(t*t for t in hits.values())>=n*len(even)
    D=sum(sum(v in e for e in M)**2 for v in range(n))
    assert 3*(len(tri)-len(even))+D<=(3*(n-2)+2)*len(M)
print('Root marking tests',1<<len(edges))
for k in range(6):assert k*(k-1)+15*(k%2)>=k+6*k*(k%2)
for bits in product((0,1),repeat=5):
    for defects in product(range(2),repeat=5):
        odd=[54+c-2*t for c,t in zip(bits,defects)]
        if sum(odd)>=274:
            if sum(bits)%2:assert odd==[55]*5
            else:assert sorted(odd)==[54,55,55,55,55]
print('Near-full five-table profiles',2**10)
cnt=0
for x,z in product(range(56),range(57)):
    if (55-x-z)%2:continue
    for s in range(56-x):
        assert x*x+55*(x%2)<=56*x
        assert s*z+55*x<=3025+54*(x%2)
        cnt+=1
print('Compatible table counts',cnt)
# In the scalar relaxation, the two upper bounds meet at D=24b.
from fractions import Fraction as F
assert F(8,15)*(62*5-15-14*5)==120
assert 167*5-120==715
T=3250*comb(57,2)
Q=3250*comb(57,3)
u=2*((T+225)//226)
e=(55*u+110)//111
assert u==45904 and e==22746
# Increasing E by 110 increases the cap on U by 222, costing more than
# it can gain. Test one whole period of the parity-rounded relaxation.
cost=min(165*j-54*2*((111*j)//110) for j in range(e,e+110))
assert 165*110>54*222 and cost==1274274
print('U, even triples, S cap, high-load cap, J cap',u,e,Q-e,11*(T-u),3025*T-cost)
a=129405276000
l=871416000
v=F(144*715,30)
assert v==3432
assert (a+v*l,63+v,2700+300*v)==(3*1040034996000,3*1165,3*344100)
assert a-144*(Q-e)==9*12857207936
print('Recomputed bounds',int((a+v*l)/3),(a-144*(Q-e))//9)
