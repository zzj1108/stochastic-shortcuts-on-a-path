"""Audit all Lean reports and independently check the numerical boundaries."""
from pathlib import Path
import re
from itertools import product
if not __debug__:raise RuntimeError("Enable assertions")
for filename,report in [("P900.lean","build.log")]:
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
    print("Lean theorem reports",len(log))
from itertools import combinations
from collections import Counter

# Work directly with all three mask bits. At the endpoint give every
# non-mask colour the maximum possible number of edges, simultaneously.
cnt=0
for rgb in product(range(27),repeat=3):
    if sum(rgb)>26:continue
    T=sum(a*b for a,b in combinations(rgb,2))
    for mask in range(1,8):
        if any(x<2 and mask>>i&1 for i,x in enumerate(rgb)):continue
        fee=sum(2*x for i,x in enumerate(rgb) if not mask>>i&1)
        assert fee+4*len(list(combinations(range(mask.bit_count()),2)))<=T
        cnt+=1
print("Endpoint profiles",cnt)

# A hub can have either one or two paths. Try all nonempty disjoint
# masks and every ownership (the value -1 denotes an outside edge).
hc=0
for k in (2,3):
 for masks in product(range(1,8),repeat=k):
    if any(a&b for a,b in combinations(masks,2)):continue
    for labels in product(range(-1,3),repeat=k):
        need=sum(j<0 or not (b>>j&1) for b,j in zip(masks,labels))
        paid=len(set(labels)-{-1})
        assert k-1<=need+paid*(paid-1)//2
        hc+=1
print("Hub profiles",hc)

# Price the two anchored accounts from direct incidences, internal middles,
# coordinate misses, and the size of intersection of the external sets.
profiles=0;costs=[set(),set()];tight=Counter()
for tip,a,b,ia,ib in product(range(2),repeat=5):
    if ia>b or ib>a:continue
    if tip and (a,b,ia,ib)!=(1,1,0,0):continue
    extraBC=bool(ia or (a and b and not tip))
    extraAC=bool(ib or (a and b and not tip))
    for rowA,colA,rowB,colB in product(range(2),repeat=4):
        left=18-a-rowA-colA
        right=18-b-rowB-colB
        extA=left-ia;extB=right-ib
        for shared in range(min(extA,extB)+1):
            A=left+extraBC+extB-shared
            B=right+extraAC+extA-shared
            profiles+=1
            costs[tip].add((A,B))
            assert A+B>=32-2*tip
            if A+B==32-2*tip:
                tight[tip]+=1
                if tip:assert shared==left==right==15
print("Column profiles",profiles,"tight non-tip and tip",tight[0],tight[1])
# DP on Pareto frontiers, without replacing max(A,B) by an average.
def frontier(candidates):
    result=set();limit=10**6
    for x,y in sorted(candidates):
        if y<limit:result.add((x,y));limit=y
    return result
def minimum(ntip):
    F={(0,0)}
    for i in range(15):
        F=frontier({(x+a,y+b)for x,y in F for a,b in costs[int(i<ntip)]})
    return min(269+12+max(x,y) for x,y in F)
assert [minimum(0),minimum(1)]==[521,520]
print("Hexagon cost relaxation without / with third tip",minimum(0),minimum(1))

# Enumerate product sizes and possible direct counts when an intersection
# is absent. Price only the spare arms guaranteed by the two matchings.
def options(size,s,cut,m):
    for x in [18,19]:
        for y in [size-1,size]:
            if s and (x!=18 or y!=size-1):continue
            if not s and x+y<18+size:continue
            if m>min(x,y):continue
            for l in range(cut+1):
                a=y-l
                yield x*a-2*min(x,a)-min(a,m)
def table(N):
    return {(i,c,m):min(os) for i,c,m in product(range(2),range(2),range(N+1))
            if (os:=list(options(N,i,c,m)))}
big=table(19);small=table(17)
minimumCost=10**6;cases=0
for i,j,c in product(range(2),repeat=3):
    if i*j*c:continue
    for m,n,l in product(range(20-i),range(18-j),range(18-c)):
        X=big[i,0,m]+small[j,c,n]-c+max(0,m+l-20)
        Y=big[i,0,m]+small[c,j,l]-j+max(0,m+n-20)
        cost=4*(i+j+c)+max(X,Y)
        assert cost>=530
        minimumCost=min(minimumCost,cost);cases+=1
print("Missing-intersection profiles",cases,"minimum in size relaxation",minimumCost)

# Test an individual recurring external branch on a face of length n.
# Stride 4 has gcd(4,n) cycles. For a non-four period a cyclic binary
# word cannot contain three consecutive ones. Take exact binary DP maxima.
from math import gcd
def cyclic(L):
    values={}
    for a,b in product(range(2),repeat=2):
        D={(a,b):a+b}
        for _ in range(2,L):
            F={}
            for (u,v),val in D.items():
                for w in range(2):
                    if u+v+w==3:continue
                    F[v,w]=max(F.get((v,w),0),val+w)
            D=F
        values[a,b]=max(val for (u,v),val in D.items() if u+v+a<3 and v+a+b<3)
    return max(values.values())
def bound(k):
    if k==4:return 12
    L=3*k;g=gcd(L,4)
    return g*cyclic(L//g)
def partitions(n,k=3):
    if n==0:yield ();return
    for u in range(k,n+1):
        for p in partitions(n-u,u):yield (u,)+p
per={k:bound(k)for k in range(3,39)}
for m,cap in ((18,48),(38,108)):
    ps={p:sum(per[k]for k in p) for p in partitions(m)}
    assert max(ps.values())==cap
    maximizers=sorted(p for p in ps if ps[p]==cap)
    assert all(p.count(4)==(m-6)//4 for p in maximizers)
    print("Block",m,"partitions",len(ps),"maximum",cap,"maximizing partitions",maximizers)
assert 48+108==156 and 520*160==83200 and 2080*160==332800

# Synthetic 18+38 certificate checks indexing and the contact rows only.
# It is not a completion of any Moore graph.
for n in (18,38):
    for p in partitions(n):
        offset=0;perm=[]
        for k in p:
            perm.extend(offset+(i+1)%k for i in range(k));offset+=k
        assert sorted(perm)==list(range(n))
        assert all(perm[i]!=i and perm[perm[i]]!=i for i in range(n))
print("All cyclic indexing checks passed")

# For a selected third tip recompute grid union and off-grid
# intersections using bit sets of the two excluded coordinates.
near=0
for a,b,d in product(range(4),range(4),range(2)):
    ca=17-a.bit_count();cb=17-b.bit_count()
    for common in range(min(ca,cb)+1):
        union=ca+cb-common
        if union+d>16:continue
        contacts=1+common+(a&b).bit_count()
        assert contacts>=17+d and contacts-2*d>=16
        if union==15:assert common==15 and a==b==3 and contacts==18
        near+=1
print("Near equality label profiles",near)
