"""Reproduce Study 860 using standard Python, with assertions enabled."""
from itertools import product, combinations
from collections import Counter
from pathlib import Path
import re
if not __debug__:raise RuntimeError("Enable assertions")
src=Path("P860.lean").read_text()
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

from itertools import permutations
from math import ceil
assert len(names)==67
# A real grid of side six. G has no edges on this host. Use selected
# subgraphs of the larger crossed graph D to exercise the projection bound.
N=build(7)
def trial(i,z):
    rows=sorted(N[i]-{z});cols=sorted(N[z]-{i})
    A={(r,c):next(iter(N[r]&N[c]))for r,c in product(rows,cols)}
    V=set(A.values())
    H={x:N[x]&V for x in V}
    assert len(V)==36 and all(len(H[x])==5 for x in V)
    for x in V:
        for y in V:
            assert sum((2*(u in H[x])+(u==x))*(2*(u in H[y])+(u==y))for u in V)==(
                25*(x==y)+4*(1-int(bool((N[x]-V)&(N[y]-V))) - int(x==y)))
    def select(R,C,T):
        F=[(T[r,a],T[r,b]) for r in R for a,b in permutations(C,2)
           if (T[r,a]+3*T[r,b]+z)%7>1]
        P={(x,y):int(y in H[x])for x in V for y in V}
        fg=set(F)
        T2={(x,r):next(T[r,c]for c in C if T[r,c] in H[x]) for x in V for r in R if x not in N[r]}
        arcs=[((x,y),w)for x,y in F for r in R if x not in N[r]
               if (w:=(T2[y,r],T2[x,r]))in fg]
        assert all((b,a) in set_arcs for set_arcs in [set(arcs)]for a,b in arcs)
        hits=Counter((a,d)for (a,b),(c,d) in arcs)
        X=Counter(a for a,b in F);Y=Counter(b for a,b in F)
        L=len(arcs);m=len(F);B=sum(d//2*2 for d in Counter(u for u,v in arcs).values())
        assert all(q<=min(X[a],Y[d])*P[a,d]for (a,d),q in hits.items())
        # Degree-weighted projections. For degree 7 the shifted grid
        # operator 6(2H+I)-J has norm 30.
        deg=Counter(x for x,y in arcs)
        for weight in [lambda u:1+(deg[u]>=3),lambda u:int(deg[u]>=3)]:
            direct=sum(weight(u) for u,v in arcs)
            xx={c:sorted((weight(u)for u in F if u[0]==c),reverse=True)+[0]*5 for c in V}
            above=sum(xx[c][k] for k in range(5) for c in V for d in H[c] if Y[d]>k)
            assert direct<=above
            s=sum(map(weight,F));t=sum(weight(u)**2 for u in F)
            for a,b in [(1,1),(1,2),(3,4),(3,2),(2,1)]:
                assert 12*a*b*above<=15*(b*b*t+a*a*m)+a*b*m*s
        return len(arcs)
    assert select(rows,cols,A)>0 and select(cols,rows,{(c,r):a for (r,c),a in A.items()})>0

def slots(z,a):
    R=sorted(N[z]-{a});C=sorted(N[a]-{z})
    A={(r,c):next(iter(N[r]&N[c]))for r,c in product(R,C)}
    V=set(A.values())
    old={};art={};links=set()
    for i,j in product(R,C):
        x=A[i,j]
        # Index the same start by the two charts determined by i and j.
        assert x==next(iter(N[i]&N[j]))
        assert j==next(iter(N[x]&N[a])) and i==next(iter(N[x]&N[z]))
        links.add(((i,z),(j,a)))
        targets={A[k,l] for k,l in product(R,C)if A[i,l] in N[A[k,j]]}
        test={A[R[(R.index(i)+s)%6],C[(C.index(j)+s)%6]]for s in range(1,6)}
        assert len(targets)==5 and targets==N[x]&V
        for w in N[x]&V:
            s=next(iter(N[z]&N[w]));t=next(iter(N[a]&N[w]))
            assert s!=i and t!=j and w==next(iter(N[x]&N[s]))==next(iter(N[x]&N[t]))
            old[x,w]=len(targets&N[w])
            art[x,w]=len(test&N[w])
        assert sum(art[x,w]for w in N[x]&V)+len(test&N[x])==5
    for w in V:
        assert sum(art[x,w]for x in N[w]&V)%2==0
    return old,art,links
arcs=set();synth=0
for z in range(50):
    for a in sorted(N[z]):
        trial(a,z)
        actual,aux,L=slots(z,a)
        if z<a:
            actual2,aux2,L2=slots(a,z)
            assert actual==actual2 and not any(actual.values())
            assert aux==aux2 and L=={(b,a)for a,b in L2}
            synth+=sum(x>=2 for x in aux.values())
        assert not arcs&L
        arcs.update(L)
assert len(arcs)==350*36 and synth>0
print("Hoffman-Singleton: 350 oriented grids, directed chart pairs",len(arcs))
print("Degree at least 2 in separate artificial routing test, one orientation per edge",synth)
from fractions import Fraction as Q
# Exact rational envelopes. Check both h endpoints at every finite order.
def bound(m,h,scale):
    R=Q(3*m,196)
    return Q(15,4)*(scale*m+h/scale)+R*h
def light(m,r):
    R=Q(3*m,196)
    return 2*(max(Q(15,4)*(r*m+(m+3*h)/r)+R*(m+h)-14*h for h in [0,m])//2)
def heavy(m,r,x):
    return max(14*(m-h)+Q(125-10*x,100)*bound(m,h,r)for h in [0,m])+Q(23072*x*x,100)
def price(x,d):
    u=d-d%2;s=max(0,u-14)
    return 100*(u+s)if x==0 else 100*u-min(100*s,(10*x-25)*u)
for i,j,d in product([0,5,7,9],[0,5,7,9],range(55)):
    assert price(i,d)+price(j,d)>=(200-2*i*j)*(d-d%2)
    if i: assert price(i,d)<=max(1400,(125-10*i)*d)
    else: assert price(i,d)%200==0
for m in range(2616):
    s=max(m-144,0)
    if m<=729:
        c=light(m,Q(1) if m<=200 else Q(3,2) if m<=400 else Q(2))
        assert 2*c<=47*m
        if m<=400:assert c<=1396+17*s and 10*c<=143*m
    elif m<=1223:c=heavy(m,Q(1,2)if m<=900 else Q(1),5)
    elif m<=1724:c=heavy(m,Q(3,4),7)
    else:c=heavy(m,Q(1,2),9)
    assert c<=1396+27*s
assert 35*54*2615+23072*81<=2700*2615-249200 and 35*54<2700
assert 412**2>=3136*54 and 412*56==23072
print("All 880 paired fee cases and all 2616 finite orders passed, symbolic tail from 2615")
# Small randomized rectangular tests include greedy clipping to exact edge demand.
from random import Random
rng=Random(860)
for _ in range(300):
    r=[rng.choice([0,0,0,5,7,9])for _ in range(56)]
    s=[rng.choice([0,0,0,5,7,9])for _ in range(56)]
    remain=3136;loss=0
    for i,j in product(range(56),repeat=2):
        w=min(remain,rng.randrange(55));remain-=w
        loss+=2*w*r[i]*s[j]
        if not remain:break
    assert loss<=412*sum(x*x for x in r+s)
def up(a,b):return -(-a//b)
D=200*3136*92625//100-1396*185250
assert D==322335000 and up(D,27)==11938334 and up(D,17)==18960883
assert up(D-27*7143499,120)==1078838 and up(D-17*12000000,80)==1479188
assert up(D-17*13000000,80)==1266688
for p in range(43121):
    m=129360-3*p
    assert 43120*max(0,m-144)+129216*p<=43120*129216
assert 185250*129216==23937264000
print("Rectangular charges and global constants passed. No degree-57 graph constructed.")
