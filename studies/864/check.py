"""Reproduce Study 864 using standard Python, with assertions enabled."""
from itertools import product, combinations
from collections import Counter
from pathlib import Path
import re
if not __debug__:raise RuntimeError("Enable assertions")
src=Path("P864.lean").read_text()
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

def allowed(n):
    return 1384+(Q(111,5) if n<=511 else Q(447,20))*max(0,n-144)
def bound(n,h,r):
    return Q(15,4)*((n+3*h)/r+r*n)+Q(3*n,196)*(n+h)-12*h
cases=0
for n in range(516):
    if 142<=n<=147:
        for h in range(n+1):
            for y in range(n+1):
                # For these y the claimed gain decreases as a increases.
                assert 2880*304*y < 3136*45961
                a=n+h
                S=19*111*y-16*15*a
                deficit=3136*(190*S-8664*3136-361*(a+y))-S*S+225*(16*a-19*y)**2
                z=960*(735*(256*(n+3*h)+361*n)+912*y*a)-max(0,deficit)
                assert z <= (allowed(n)+12*h)*960*196*304
                cases+=1
    else:
        for h in (0,n):
            assert bound(n,h,Q(19,16) if n<=400 else Q(2))<=allowed(n)
print("Orders 0 through 515, critical triples",cases)
# Read the independent CSV and compare every entry with the Lean table.
rows=[list(map(int,i)) for i in list(csv.reader(Path('prices.csv').open()))[1:]]
inside=src.split('def table : List Band := [')[1].split('def weight')[0]
assert rows==[list(map(int,re.findall(r'\d+',line)))for line in inside.splitlines()if '⟨' in line]
assert len(rows)==37
T=Q(12);lower=516
fees=[];margins=[]
for lo,hi,m,c,*ws in rows:
    assert lo==lower and len(ws)==27 and m>0 and c>0
    stop=hi or lo
    assert (hi and lo<=hi) or (lo==rows[-1][0] and not any(ws))
    lower=stop+1
    mark=Q(m,1000);alpha=Q(c,10)
    for n in range(lo,stop+1):
        rate=(Q(447,20) if n<=1000 else Q(111,5))
        cost=(T+Q(225,16)/alpha)*n+3136*mark
        slack=1384+rate*(n-144)-cost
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

assert (Q(15,2)+Q(1014,196))*338 <= 16*338-1124
assert (16*339-1124)//2+1==2151
for n in range(512,1001):
    D=16*n-1124; h=Q(9*n-2176,20); target=Q(111*n-9064,5)
    assert 2*D-8*n-4*h==target
    r=Q(7,12)
    assert Q(3*n,196)+Q(15,4)/r>12
    assert D+Q(15,4)*(h/r+n*r)+(Q(3*n,196)-12)*h<=target
print("Deletion and density tests passed at all 489 middle orders")
rng=Random(864)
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
                        if second==r:
                            t=pi[z]
                            assert sigma[z]!=t and sigma[t]!=z
                            assert mu(mu(z,a[t]),mu(t,a[z]))==p
                            occurrences+=1
                    transports+=1
    assert triangles%120==0
    print("Degree",degree,"copies",triangles//120,"rooted edges",transports,"chart occurrences",occurrences)
# Local nonempty model for the turn relation. This tests just the
# adjacency facts, not the Moore graph parameters or full row matchings.
edge=[('u','a'),('u','c'),('p','b'),('p','d'),('a','d'),('b','c'),
      ('v','p'),('v','e'),('v','f'),('u','q')]
A={x:set() for x in 'uvpqabcdef'}
for x,y in edge:A[x].add(y);A[y].add(x)
assert all(not A[x]&A[y] for x,y in edge)
assert all(len(A[x]&A[y])<=1 for x,y in combinations(A,2))
assert A['a']&A['c']=={'u'} and A['b']&A['d']=={'p'}
assert 'c' not in A['e'] and 'a' not in A['f']
print("Nonempty local mate model checked")
def derange(k):
    perm=list(range(k))
    while True:
        rng.shuffle(perm)
        if all(i!=v for i,v in enumerate(perm)):return perm

def barrier(H,S,T):
    rest=set(range(len(H)))-S-T;odd=0
    while rest:
        todo=[rest.pop()];size=0
        while todo:
            i=todo.pop()
            size+=len(H[i]&T)
            todo.extend(rest&H[i])
            rest-=H[i]
        odd+=size%2
    return max(0,2*len(T)-2*len(S)+odd-sum(len(H[i]-S) for i in T))

# Exhaustive barriers at all derangements on five letters, including
# each possible simple supergraph of the undirected support.
from itertools import permutations
tests=0
for p in permutations(range(5)):
    if any(i==v for i,v in enumerate(p)):continue
    hits=sum(p[p[i]]==i for i in range(5))//2
    spare=[(i,j) for i,j in combinations(range(5),2) if p[i]!=j and p[j]!=i]
    for mask in range(2**len(spare)):
        H=[set()for _ in p]
        for i,j in list(enumerate(p))+[e for k,e in enumerate(spare) if mask>>k&1]:
            H[i].add(j);H[j].add(i)
        for v in product(range(3),repeat=5):
            S={i for i in range(5) if v[i]==1};T={i for i in range(5) if v[i]==2}
            assert barrier(H,S,T)<=2*hits;tests+=1
H=[set() for _ in range(56)]
def link(u,v):
    H[u].add(v);H[v].add(u)
for a,b in [(1,18),(18,36),(36,56)]:
    for i in range(a,b):link(i,i+1 if i+1<b else a)
    link(a,0)
assert min(map(len,H))==2 and barrier(H,set(),{0})==2
print("Five-row exhaustive barrier checks",tests,"and 56-row example checked")

# Paired graphs without any Moore assumption. An edge is placed in
# two charts, never twice in a chart. Recompute the deletion order.
def trial(n,k,density):
    graphs=[[set()for _ in range(n)] for _ in range(k)];pairs=[]
    for x,y in combinations(range(n),2):
        order=list(range(k));rng.shuffle(order)
        for z,t in zip(order[::2],order[1::2]):
            if rng.random()>density:continue
            pairs.append((x,y,z,t))
            for j in (z,t):
                graphs[j][x].add(y);graphs[j][y].add(x)
    ranks=[]
    for graph in graphs:
        r=[n]*n
        for b in range(n):
            low=[i for i in range(n) if r[i]==n and len(graph[i])<9]
            if not low:break
            i=rng.choice(low)
            r[i]=b
            for v in graph[i]:graph[v].remove(i)
        ranks.append(r)
    active={x for x in range(n) if any(r[x]==n for r in ranks)}
    K=sum(r[x]==n for r in ranks for x in active)
    Q=B=0;charge=Counter()
    for x,y,z,t in pairs:
        gone=[a for a in [z,t] if min(ranks[a][x],ranks[a][y])<n]
        Q+=2-len(gone);B+=int(not gone)
        if len(gone)==1:
            j=gone[0];u=min([x,y],key=lambda i:ranks[j][i])
            assert u in active and ranks[j][u]<n
            charge[u,j]+=1
    assert sum(charge.values())==Q-2*B and max(charge.values(),default=0)<=8
    assert Q-2*B<=8*(len(active)*k-K)
    return Q,B
samples=[trial(36,12,rng.uniform(.27,.50)) for _ in range(120)]
assert any(b and q>2*b for q,b in samples)
print("120 synthetic paired peelings tested, mixed outcomes",sum(0<2*b<q for q,b in samples))
C=20*(6272*92625-1384*185250)
assert C==6491160000 and (C-1)//447==14521610 and (C-1)//444==14619729
assert [ceil(Q(C-447*w,2400)) for w in (13000000,14250000,14500000)]==[283400,50588,4025]
J=(C-444*14550000)//3
assert J==10320000 and ceil(Q(J,856))==12057
K=12057*339;uses=12057*2151
assert K==4087323 and uses==25934607 and uses+8*K==58633191
assert ceil(Q(uses+8*K,448))==130878 and ceil(Q(uses,27))==960541
assert ceil(Q(uses+8*K-448*100000,2))==6916596
print("Thresholds and double-survival alternatives verified")
