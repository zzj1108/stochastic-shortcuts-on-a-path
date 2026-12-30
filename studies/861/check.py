"""Reproduce Study 861 using standard Python, with assertions enabled."""
from itertools import product, combinations
from collections import Counter
from pathlib import Path
import re
if not __debug__:raise RuntimeError("Enable assertions")
src=Path("P861.lean").read_text()
log=Path("build.log").read_text().splitlines()
assert not re.search(r'\b(?:sorry|admit|axiom|native_decide|unsafe|partial)\b',src)
names=re.findall(r'^#print axioms (\S+)',src,re.M)
assert len(log)==len(names)==len(set(names))==src.count('theorem ')
for line,name in zip(log,names):
    assert line.startswith("'"+name+"' ")
    if not line.endswith('does not depend on any axioms'):
        ax=line.split("depends on axioms: [")[1].removesuffix("]").split(", ")
        assert set(ax)<={'Classical.choice','propext','Quot.sound'}
print('Lean axiom reports audited',len(log))
def build(q):
    N=[set()for _ in range(q*q+1)]
    def add(i,j):
        N[i].add(j);N[j].add(i)
    if q==3:
        pairs=list(combinations(range(5),2))
        for i,j in combinations(range(10),2):
            if not set(pairs[i])&set(pairs[j]):add(i,j)
    else:
        for i,j in product(range(5),repeat=2):
            add(5*i+j,5*i+(j+1)%5)
            add(25+5*i+j,25+5*i+(j+2)%5)
            for k in range(5):add(5*i+j,25+5*k+(i*k+j)%5)
    assert all(len(a)==q for a in N)
    assert all(len(N[i]&N[j])==int(j not in N[i])for i,j in combinations(range(len(N)),2))
    return N

from fractions import Fraction as Q
from random import Random
from math import ceil
assert len(names)==71
bands=[(687,931,47,5,9),(932,1197,55,12,13),(1198,1291,66,12,13),
       (1292,1352,70,10,11),(1353,1414,72,12,13),(1415,1511,75,6,7),
       (1512,1695,79,7,9),(1696,2167,86,2,3),(2168,2700,96,2,3)]
def allowed(n):return 1381+26*max(0,n-144)
def bound(n,h,r):
    return Q(15,4)*((n+3*h)/r+r*n)+Q(3*n,196)*(n+h)-Q(27,2)*h
for n in range(687):
    if 143<=n<=145:
        for h in range(18,n+1):
            assert bound(n,h,Q(6,5))<=allowed(n)
        for h in range(18):
            for a in range(n+h+1):
                for y in range(n+1):
                    # Unexpanded residual deficit from the first layer.
                    w=111*y-15*a
                    deficit=3136*(10*w-24*3136-a-y)-w*w+225*(a-y)**2
                    z=960*(735*(2*n+3*h)+3*y*(n+h))-max(0,deficit)
                    assert 2*z <= (2*allowed(n)+27*h)*960*196
    else:
        for h in (0,n):
            assert bound(n,h,Q(1 if n<=400 else 2))<=allowed(n)
tested=[]
for lo,hi,j,p,q in bands:
    r=Q(p,q);u=Q(12209-94*j,10000)
    for n in range(lo,hi+1):
        for h in [0,n]:
            cost=Q(27,2)*(n-h)+u*(Q(15,4)*(h/r+r*n)+Q(3*n*h,196))
            assert cost+Q(23072*j*j,10000)<=allowed(n)
        tested.append(n)
assert tested==list(range(687,2701))
rate=max(Q(27,2),Q(12209-94*96,10000)*54)
assert rate<26 and rate*2701+Q(23072*96*96,10000)<=allowed(2701)
print("Orders 0 through 2700 verified, then a linear tail. All critical first-layer sizes verified.")
marks=[0]+list(range(47,97))
def fee(j,d):
    return (max(10000*d,20000*d-135000) if j==0 else
            min(10000*d,max(135000,(12209-94*j)*d)))
def raw(j,d):
    return 0 if d<2 else fee(j,d)
for j,k,d in product(marks,marks,range(55)):
    assert raw(j,d)+raw(k,d)>=(20000-2*j*k)*(d-d%2)
for j,d in product(marks,range(55)):
    for t in range(55-d):
        assert raw(j,d+t)<=fee(j,d)+20000*t
        if d<=13:assert raw(j,d+t)<=10000*d+20000*t
print("Paired cases",len(marks)**2*55,"and all degree changes up to 54 verified.")
rng=Random(861)
# Arbitrary graphs test the accounting for deletions only.
def peel(adj,s):
    alive=set(adj)
    lost=0
    while len(alive)>144:
        u=min(alive,key=lambda x:(len(adj[x]&alive),x))
        if len(adj[u]&alive)>s:break
        lost+=len(adj[u]&alive);alive.remove(u)
    assert lost==sum(map(len,adj.values()))//2-sum(len(adj[v]&alive)for v in alive)//2
    assert lost<=s*(len(adj)-len(alive))
    for j in (0,47,72,96):
        assert sum(raw(j,len(adj[v])) for v in adj)<=sum(fee(j,len(adj[v]&alive)) for v in alive)+30000*lost
    full=set(adj)
    while True:
        drop={u for u in full if len(adj[u]&full)<=s}
        if not drop:break
        full-=drop
    assert max(0,len(alive)-144)==max(0,len(full)-144)
for q in range(2,15):
    adj={i:set() for i in range(210)}
    for i,j in combinations(adj,2):
        if rng.randrange(210)<q:adj[i].add(j);adj[j].add(i)
    for s in range(1,9):peel(adj,s)
print("104 independent peeling tests on synthetic graphs verified.")
# Reconstruct complete-graph colours for each centred path on both small hosts.
for degree in (3,7):
    N=build(degree);links=0;hits=0
    def meet(a,b):
        U=N[a]&N[b];assert len(U)==1
        return next(iter(U))
    for x in range(len(N)):
        for i,A in combinations(sorted(N[x]),2):
            M=[(z,meet(z,A))for z in sorted(N[i]-{x})]
            assert set(a for z,a in M)==N[A]-{x}
            for (z,a),(u,v) in combinations(M,2):
                j=meet(z,v);B=meet(a,u);y=meet(j,B)
                assert u==meet(i,B) and v==meet(j,A)
                assert {z,a,u,v}.isdisjoint({x,y,j,B,i,A})
                assert len({x,y,z,a,u,v,j,B,i,A})==10
                assert y in N[x] # saturated small hosts
                links+=1
    for z in range(len(N)):
        for a in N[z]:
            if a<z: continue
            R=sorted(N[z]-{a}); C=sorted(N[a]-{z})
            T={(i,j):meet(i,j) for i in R for j in C}
            V=set(T.values())
            S={(i,j)for i in R for j in C if rng.randrange(5)<2}
            H={v:N[v]&V for v in V}
            multi=Counter(v for ij in S for v in H[T[ij]])
            r=Counter(i for i,j in S);c=Counter(j for i,j in S)
            e=sum(T[b] in H[T[t]] for b,t in combinations(S,2))
            n=len(S);k=degree-2
            assert sum(v*v for v in multi.values())==(k+1)*n+n*n-sum(v*v for v in r.values())-sum(v*v for v in c.values())-2*e
            assert sum(v*(v-1)for v in multi.values())<=min(len(r),len(c))*(k*n-len(multi))
            hits+=1
    print("Degree",degree,"direct closure pairs",links,"grid moment tests",hits)
# Independent nonsaturated edge-colour data, with no claim of realization.
for _ in range(60):
    deg=[[0]*56 for _ in range(56)]
    for i,j in combinations(range(56),2):
        w=rng.randrange(56)
        deg[i][w]+=1;deg[j][w]+=1
    for col in zip(*deg):
        assert sum(t%2==0 for t in col)%2==0
    for row in deg:
        assert sum(t%2==0 for t in row[1:])==sum(t-t%2 for t in row[1:])+row[0]
for n in range(55):
    a=n-n%2; t=max(a-14,0)
    assert 27*2*(a-t)>=14*a
D=1755*185250
assert D==325113750 and D==26*12504375
assert [ceil(Q(D-26*w,120)) for w in (7143499,11938333,12504374)]==[1161524,122643,1]
assert [ceil(Q(D-3*k*13000000,26-3*k)) for k in (1,2,4,6,8)]==[12439729,12355688,12079554,11389219,6556875]
assert [ceil(Q(D,3*k))for k in (1,2,8)]==[108371250,54185625,13546407]
assert 27*(322335000-17000000*13)==40*68401125
assert 55*56-(56*56+56-448-392-2*168)//7==2792==54*56-232
assert 3136*92625==2*145236000
print("Witness, closure and core constants verified. No degree-57 example assumed in the tests.")
