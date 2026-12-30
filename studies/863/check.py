"""Reproduce Study 863 using standard Python, with assertions enabled."""
from itertools import product, combinations
from collections import Counter
from pathlib import Path
import re
if not __debug__:raise RuntimeError("Enable assertions")
src=Path("P863.lean").read_text()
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
def allowed(n):return 1381+(Q(45,2) if n<=581 else 23)*max(0,n-144)
def bound(n,h,r):
    return Q(15,4)*((n+3*h)/r+r*n)+Q(3*n,196)*(n+h)-Q(27,2)*h
for n in range(597):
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
# Read the independent CSV and compare every entry with the Lean table.
rows=[list(map(int,i)) for i in list(csv.reader(Path('prices.csv').open()))[1:]]
inside=src.split('def table : List Band := [')[1].split('def weight')[0]
assert rows==[list(map(int,re.findall(r'\d+',line)))for line in inside.splitlines()if '⟨' in line]
assert len(rows)==35
T=Q(27,2);lower=597
fees=[];margins=[]
for lo,hi,m,c,*ws in rows:
    assert lo==lower and len(ws)==27 and m>0 and c>0
    stop=hi or lo
    assert (hi and lo<=hi) or (lo==rows[-1][0] and not any(ws))
    lower=stop+1
    mark=Q(m,1000);alpha=Q(c,10)
    for n in range(lo,stop+1):
        rate=(23 if n<=1634 else Q(45,2))
        cost=(T+Q(225,16)/alpha)*n+3136*mark
        slack=1381+rate*(n-144)-cost
        assert slack>=0
        margins.append(slack)
    assert T+Q(225,16)/alpha<rate
    F={}
    for B,j in zip(range(2,55,2),ws):
        w=Q(j,20);assert 0<=w<=2 and alpha*w*w<=T
        F[B]=T+w*(B-Q(3*stop,196))-alpha*w*w
        assert F[B]>=0
        for k in range(1,28):
            assert F[B]<=k*T+w*(B-Q(3*stop,196))-k*alpha*w*w
    fees.append((mark,F))
print("Bands",len(rows),"tail from",lower-1,"minimum chart slack",min(margins))
ncheck=0
for (x,f),(y,g) in product(fees,repeat=2):
    for B in range(2,55,2):
        assert max(0,2*B-f[B]-g[B])**2<=4*B*x*y
        ncheck+=1
print("Ordered marked pairs with even totals",ncheck)
for d in range(55):
    for t in range(55-d):
        orig=d+t;b=orig-orig%2
        if d<=7:
            assert d+2*t>=b and d+2*t+min(b,T)>=2*b
        assert max(d,2*d-T)+2*t>=max(b,2*b-T)
assert (Q(15,2)+Q(930,196))*310 <= 16*310-1164
# Verify every critical order for the high-degree subset certificate.
# The two upper estimates for the plain charge are respectively decreasing
# and increasing in h. Evaluate them at their common target cutoff.
for n in range(582,1635):
    D=16*n-1164; h=Q(3*n-938,11); target=Q(45,2)*n-1859
    assert 2*D-8*n-Q(11,2)*h==target
    s=Q(12,25)
    assert Q(3*n,196)+Q(15,4)/s>T
    assert D+Q(15,4)*(h/s+n*s)+(Q(3*n,196)-T)*h<=target
print("Small orders, deletion bounds and 1053 middle orders verified")
rng=Random(863)
# Test actual crossed edges at both smaller Moore degrees.
for degree in (3,7):
    N=build(degree)
    def mu(a,b):
        common=N[a]&N[b];assert len(common)==1
        return next(iter(common))
    triangles=transports=occurrences=0
    for i in range(len(N)):
        row={u:x for x in N[i] for u in N[x]-{i}}
        for x in N[i]:
            R=N[i]-{x}
            for u,v in product(N[x]-{i},repeat=2):
                if u==v:continue
                U={r:mu(r,u) for r in R}
                V={r:mu(r,v) for r in R}
                sigma={r:row[mu(u,V[r])] for r in R}
                inv={r:row[mu(v,U[r])] for r in R}
                assert set(sigma.values())==R and all(inv[sigma[r]]==r!=sigma[r] for r in R)
                for r in R:
                    p,q=V[r],U[r];h=sigma[r];k=mu(u,p);l=mu(v,q)
                    assert h==row[k] and inv[r]==row[l]
                    assert (sigma[h]==r)==(row[k]==row[l])
                    assert U[h] in N[p]
                    triangles+=int(sigma[h]==r)
                    if (u,v)>(p,q):continue
                    A=R-{r,h}
                    a={z:mu(u,z) for z in A};b={z:mu(p,z) for z in A}
                    pi={z:row[mu(p,a[z])] for z in A}
                    assert set(pi.values())==A and all(pi[z]!=z and b[pi[z]] in N[a[z]] for z in A)
                    for z in A:
                        # Square from the two columns in the chart at (i,z).
                        middle=row[mu(u,b[z])]
                        second=row[mu(mu(middle,a[z]),b[z])]
                        assert (second==r)==(pi[pi[z]]==z)
                        occurrences+=int(second==r)
                    transports+=1
    assert triangles%120==0
    print("Degree",degree,"copies",triangles//120,"rooted edges",transports,"chart occurrences",occurrences)
# Synthetic tests of nontrivial orbits and of the forbidden-arc inequality.
def derange(k):
    perm=list(range(k))
    while True:
        rng.shuffle(perm)
        if all(i!=v for i,v in enumerate(perm)):return perm
for _ in range(400):
    p=derange(54);seen={z for z in range(54) if p[p[z]]==z}
    assert len(seen)%2==0 and {p[z] for z in seen}==seen
    s=derange(56);T={i for i in range(56)if rng.randrange(10)<9}
    free={tuple(sorted((i,s[i]))) for i in T if s[i] in T}
    hits=sum(s[s[i]]==i for i in range(56))//2
    assert max(0,2*len(T)-56-len(free))<=hits
print("400 synthetic derangement pairs verified")
D=6272*92625-1381*185250
assert D==325113750 and D//23==14135380
assert [ceil(Q(D-23*w,120)) for w in [7143499,13000000,14135380]]==[1340111,217615,1]
assert 2*D==45*14449500
J=2*D-45*14250000
assert J==8977500 and ceil(Q(J,1490))==6026
assert 6026*1907==11491582 and ceil(Q(6026,57))==106
assert 11491582//2==5745791 and ceil(Q(11491582,324))==35468
print("Global thresholds and propagation counts verified")
