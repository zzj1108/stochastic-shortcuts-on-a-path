"""Reproduce Study 862 using standard Python, with assertions enabled."""
from itertools import product, combinations
from collections import Counter
from pathlib import Path
import re
if not __debug__:raise RuntimeError("Enable assertions")
src=Path("P862.lean").read_text()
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
import csv
def allowed(n):return 1381+24*max(0,n-144)
def bound(n,h,r):
    return Q(15,4)*((n+3*h)/r+r*n)+Q(3*n,196)*(n+h)-Q(27,2)*h
for n in range(401):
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
table=list(csv.DictReader(Path("bands.csv").open()))
assert len(table)==73
cases=0
for mode,p,cap,least in [('A',Q(1,2),Q(96,100),41),('B',Q(561,1000),Q(89,100),39)]:
    marks=[0]+list(range(least,int(100*cap)+1))
    def a(j):
        q=Q(j,100)
        return 1+p*p-2*p*q+2*(cap-p)*max(0,p-q)
    def price(n):
        return (1381+Q(257,10)*(n-144) if mode=='A' else 24*n-2075+1311*(627<=n<=1830))
    def fee(j,d):
        return max(2*d-Q(27,2),d) if j==0 else min(d,max(Q(27,2),a(j)*d))
    def raw(j,d):
        return 0 if d<=1 else fee(j,d)
    fees={(j,d):fee(j,d) for j,d in product(marks,range(55))}
    pay={(j,d):raw(j,d) for j,d in fees}
    for j,k,d in product(marks,marks,range(55)):
        assert pay[j,d]+pay[k,d]>=(2-Q(2*j*k,10000))*(d-d%2)
        cases+=1
    for j,d in fees:
        for t in range(55-d):
            assert pay[j,d+t]<=fees[j,d]+2*t
            if d<=8:assert pay[j,d+t]<=d+2*t
    n0=401
    for row in table:
        if row['policy']!=mode:continue
        lo,hi,j,b,c=[int(row[key] or 0)for key in ('lo','hi','j','num','den')]
        assert n0==lo and j in marks and (not j or 0<a(j)<=1)
        r=Q(b,c);rent=Q(23072*j*j,10000)
        if not hi:
            assert lo>1830 and r==0
            slope=max(Q(27,2),54*a(j))
            assert slope*lo+rent<=price(lo) and slope<price(lo+1)-price(lo)
            print('Policy',mode,'orders through',lo-1,'and tail slope',slope,'verified')
            n0=None;continue
        for n in range(lo,hi+1):
            for h in (0,n):
                value=bound(n,h,r) if not j else Q(27,2)*(n-h)+a(j)*(Q(15,4)*(h/r+r*n)+Q(3*n*h,196))
                assert value+rent<=price(n)
                if mode=='B':assert value<=24*n
        n0=hi+1
    assert n0 is None
print('Paired tests',cases,'with changes of degree and critical integer residuals verified')
assert all(bound(n,h,Q(2))<=Q(2067,100)*n for n in range(627) for h in (0,n))
assert (24-Q(2067,100))*627>=2075 and 9*627>=2075+Q(23072*39**2,10000)
rng=Random(862)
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
    for j in (0,39,72,89):
        assert sum(raw(j,len(adj[v])) for v in adj)<=sum(fee(j,len(adj[v]&alive)) for v in alive)+3*lost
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
# Enumerate the full crossed relations, independently of any chart.
from collections import defaultdict
for deg in (3,7):
    N=build(deg)
    def meet(a,b):
        common=N[a]&N[b];assert len(common)==1
        return next(iter(common))
    copies=Counter();hexagons=Counter();total=0
    for i in range(len(N)):
        row={u:x for x in N[i] for u in N[x]-{i}}
        flags={(u,v)for u in row for v in row if u!=v and row[u]==row[v]}
        D={(u,v):{(meet(v,y),meet(u,y))for y in N[i]-{row[u]}}for u,v in flags}
        for f,g in combinations(sorted(flags),2):
            assert (f in D[g])==(g in D[f])
            third=D[f]&D[g];assert len(third)<=1
            if f not in D[g]:continue
            total+=1
            u,v=f;p,q=g;x=row[u];r=row[p]
            k=meet(u,p);l=meet(v,q)
            assert third==({(l,k)} if row[k]==row[l] else set())
            H=frozenset([u,x,i,r,p,k]);assert len(H)==6
            assert all(len(N[t]&H)==2 for t in H)
            hexagons[H]+=1
            assert (N[row[k]]&N[v]&N[q]=={l})==bool(third)
            if third:
                S=H|{row[k],l,q,v};assert len(S)==10
                assert all(len(N[t]&S)==3 for t in S)
                copies[S]+=1
        for _ in range(4):
            S={f for f in flags if rng.randrange(3)==0}
            e=sum(len(D[f]&S) for f in S)//2
            w=sum(len(A&S)*(len(A&S)-1)//2 for A in D.values())
            m=sum(row[f[0]]!=row[g[0]]for f,g in combinations(S,2))
            good=sum(g in D[f] and bool(D[f]&D[g])for f,g in combinations(S,2))
            assert e+w-m<=good
    assert set(copies.values())=={60} and set(hexagons.values())=={6}
    print('Degree',deg,'rooted crossed edges',total,'hexagons',len(hexagons),'copies',len(copies))
# Check the labelled ten-vertex graph against disjoint 2-subsets.
labels=dict(zip('ixrsuvpqkl','01 23 24 34 04 14 03 13 12 02'.split()))
E={frozenset(t) for t in 'ix ir is xu xv rp rq sk sl uq vp uk pk vl ql'.split()}
assert E=={frozenset([a,b]) for a,b in combinations(labels,2) if not set(labels[a])&set(labels[b])}
for t,x,y in product(range(56),range(2),range(2)):
    assert (t-1)*(t-2)+y*t>=56*x+y+16*x*(t-9)
assert all(y*y-176*y+6944<0 for y in range(73,117))
assert 117**2-176*117+6944==41
assert 56*56*6//117==160
D=6272*92625-1381*185250
assert D==325113750
assert ceil(Q(10*D,257))==12650341 and ceil(Q(10*D-257*7143499,1200))==1179382
assert ceil(Q(D,24))==13546407
a=D-24*13000000
assert ceil(Q(a,120))==109282 and ceil(Q(a,1311))==10003
assert ceil(Q(10003,57))==176 and ceil(Q(10003,2))==5002
assert (15*627//2+1)*10003==47044109
assert ceil(Q(47044109,324))==145198 and ceil(Q(47044109,54))==871188
print("Support, component, global and multiplicity constants verified.")
