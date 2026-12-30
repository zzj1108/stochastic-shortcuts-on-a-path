"""Reproduce Study 858 using standard Python, with assertions enabled."""
from itertools import product, combinations
from collections import Counter
from pathlib import Path
import re
if not __debug__:raise RuntimeError("Enable assertions")
src=Path("P858.lean").read_text()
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

assert len(names)==85
from itertools import permutations
# Enumerate cells by column pairs; eliminate the intermediate row in a
# different way by tabulating the three actual links independently.
def square(rows,cols,Q):
    V=[(x,a,s)for x in rows for a,s in permutations(cols,2)]
    A={v:set()for v in V}
    inv={}
    for x,a in product(rows,cols):
        assert {Q(a,j,x)for j in cols}==set(rows) and Q(a,a,x)==x
        for j in cols:
            assert Q(j,a,Q(a,j,x))==x
            inv[x,a,Q(a,j,x)]=j
    D=Counter();peak=Counter()
    for x in rows:
        for a,j in permutations(cols,2):
            u=Q(a,j,x);q=Q(a,j,u)
            if q==x:
                D[x,a]+=1
                continue
            s=inv[q,j,x];d=inv[x,a,q]
            assert s!=a and s!=j and d!=a and d!=j
            A[x,a,s].add((q,j,d));peak[x,a,q]+=1
    for x,a,s in V:
        row=A[x,a,s]
        test=set()
        for j in cols:
            if j==a:continue
            q=Q(s,j,x)
            if q==x:continue
            for u in rows:
                if Q(j,a,q)==u and Q(j,a,u)==x:
                    test.add((q,j,inv[x,a,q]))
        assert test==row and all((x,a,s)in A[w]for w in row)
        assert len(row)==len({v[0]for v in row})==len({v[1] for v in row})
    E=0
    for x,a in product(rows,cols):
        vals=[len(A[x,a,s]) for s in cols if s!=a]
        k=sum(v>0 for v in vals)
        assert max(peak[x,a,q]for q in rows)<=k
        assert D[x,a]+sum(vals)==len(cols)-1
        E+=sum(max(0,v-1) for v in vals)
    active=[u for u in V if len(A[u])>=2 or any(len(A[v])>=2 for v in A[u])]
    assert E==sum(len(A[u])-1 for u in active)
    return sum(D.values()),E,Counter(map(len,A.values())),len(active)
def host(q):
    N=build(q); copies=Counter();triangles=Counter();frames=0;total=0
    for i in range(len(N)):
        for z in sorted(N[i]):
            frames+=1
            R=sorted(N[i]-{z});C=sorted(N[z]-{i})
            cells={(x,a):next(iter(N[x]&N[a]))for x,a in product(R,C)}
            # Test actual double rectangles directly by induced degrees.
            for x,y in combinations(R,2):
                for a,b in combinations(C,2):
                    W=frozenset((i,z,x,y,a,b,cells[x,a],cells[y,b],cells[x,b],cells[y,a]))
                    if all(len(N[v]&W)==3 for v in W):copies[W]+=1
            Q={(a,j,x):next(r for r in R if cells[r,j]in N[cells[x,a]])
               for a,j in permutations(C,2) for x in R}
            D,E,deg,m=square(R,C,lambda a,j,x: x if a==j else Q[a,j,x])
            assert D==len(R)**2*(len(R)-1) and E==m==0
            total+=D
            V=[(x,a,b)for x in R for a,b in permutations(C,2)]
            F={v:set() for v in V}
            lookup={v:t for t,v in cells.items()}
            rowmaps={(x,a,y):next(l for r,l in
                     (lookup[v] for v in N[cells[x,a]] if v in lookup) if r==y)
                     for x,y in permutations(R,2)for a in C}
            for x,a,b in V:
                F[x,a,b]={(y,rowmaps[x,b,y],rowmaps[x,a,y]) for y in R if y!=x}
            for u in V:
                endpoints=set()
                for v in F[u]:
                    assert u in F[v]
                    for w in F[v]-{u}:
                        assert w[0]!=u[0] and w not in endpoints
                        endpoints.add(w)
                        if u<v<w and w in F[u]:
                            W=frozenset([i]+[j for x,a,b in (u,v,w)for j in (x,cells[x,a],cells[x,b])])
                            assert len(W)==10 and z not in W and all(len(N[h]&W)==3 for h in W)
                            triangles[i,z,W]+=1
    assert all(n==30 for n in copies.values())
    expected=Counter({(i,z,W):2 for W in copies for i in W for z in N[i]-W})
    assert triangles==expected and len(copies)=={3:1,7:525}[q]
    assert total==120*len(copies)
    print('Host degree, oriented grids, copies, ambient triangles, directed returns',
          q,frames,len(copies),sum(triangles.values()),total)
for q in (3,7):host(q)
# Inverse and Latin laws alone. No Moore condition is imposed here.
p=11;h=list(range(p));h[1],h[2],h[-1],h[-2]=2,1,p-2,p-1
Q=lambda a,j,x:(x+h[(j-a)%p])%p
D,E,f,m=square(range(p),range(p),Q)
assert D==0 and E==484 and m==484
assert any(Q(j,k,Q(a,j,0))==Q(a,k,0) for a,j,k in permutations(range(p),3))
print('Synthetic grid 11, returns, excess, sizes, retained',D,E,sorted(f.items()),m)
for d in range(56):
    for k in range(56-d):
        L=55-d
        if (not k and L) or (k==1 and L>53+d):continue
        e=L-k
        assert e<=53 and 54*e+53*d<=2915
        for peak in range(k+1):assert e+max(peak+d-2,0)<=53
for r in range(161):
    for g in range(r+1):
        assert r*r>=5*r-6 and r*r+g*r>=7*r+3*g-12
    assert r*r+132>=23*r+2*max(0,r-12)
    assert (12-r)*r<=11*(12-r) if r<12 else True
# Minimize the required number of triangles for each candidate excess.
def ceildiv(a,b):return -(-a//b)
for n in range(161):
    best=0
    for E in range(n%2,54*n+1,2):
        T=max(0,ceildiv(23*E-n*n-104*n-336,6))
        if n==144:T=max(T,ceildiv(768-37*(1584-E),12))
        assert 3*E<=4686+63*max(n-144,0)+2*T
        if T==0:best=max(best,E)
    if n in (143,144,145,160):print('n, triangle-free arithmetic ceiling',n,best)
assert 57*(1568-1562)*3==1026 and 3250*1026==3334500
assert 18*10+4*540==2340 and 1425*2340==3334500
assert 3250*17==55250 and 3136*53*92625==15395016000
for P in range(58):
    for q in range(P+1):
        W=max(0,ceildiv(1026-18*q-4*(P-q),63))
        assert 18*W+18*q+4*(P-q)>=306
print('Local, global and rounded constants passed. No degree-57 graph constructed.')
