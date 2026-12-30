"""Reproduce Study 854 using standard Python, with assertions enabled."""
from itertools import product, combinations
from collections import Counter
from pathlib import Path
import re
if not __debug__:raise RuntimeError("Enable assertions")
src=Path("P854.lean").read_text()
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
# Integer checks on the support bounds.
assert 1596+(3*3076699*1625)//(3250*1511)==4650
assert all((x+y)*28<=784+x*y for x,y in product(range(29),repeat=2))
assert max(j for j in range(1626)if j*(3250-j)<=113*160 and j*(58-j)<=160)==2
def lower(m,eu):
    aa=min(m*(m-1),(784*m+2*m*m)//28-2*m)
    if eu:aa=min(aa,2*m*(2*(m//5)-1))
    return 344960*m-6050*aa-110*m*(m-1)
assert all(lower(m,False)>=3076700 for m in range(11,162))
assert lower(10,True)==3076700
assert min(5*o-2*1540*m*110 for o,m in [(1664300,5),(1997136,9)])==6627500
assert min(15*o-2*1540*m*110 for o,m in [(1664300,5),(1997136,9)])==23270500
assert 134*4000000>=73*6627500 and 864*3076700>=73*23270500
print('Minimum price at 10 edges',lower(10,True),'at 11 to 161 edges',min(lower(m,False)for m in range(11,162)))
print('K and W upper bounds',6922916000-6627500//5,2*((15*7773584000-23270500)//30))

# Independent trace algorithm. Mark every occurrence of H in a cyclic
# word, use all ordered run lengths of A, then divide by mark multiplicity.
def matmul(a,b):
    c=list(zip(*b))
    return [[sum(x*y for x,y in zip(r,s))for s in c]for r in a]
def tr(a):return sum(row[i]for i,row in enumerate(a))
def parts(n,k):
    if k==1:yield (n,)
    else:
        for a in range(n+1):
            for b in parts(n-a,k-1):yield (a,)+b
def marks(q,C,H):
    n=len(C);p=[[[int(i==j)for j in range(n)]for i in range(n)],C]
    for t in range(2,6):
        p.append([[(q-1)*a-b+q**(t-2)for a,b in zip(x,y)]for x,y in zip(p[t-2],p[t-1])])
    b=[matmul(H,a)for a in p]
    d=[]
    for k in range(1,7):
        s=0
        for a in parts(6-k,k):
            v=b[a[0]]
            for j in a[1:]:v=matmul(v,b[j])
            s+=tr(v)
        assert (6*s)%k==0
        d.append(6*s//k)
    delta=-sum((-2)**k*v for k,v in enumerate(d,1))
    assert delta%12==0
    return delta//12,tuple(d)

def spectrum(n):
    base=[{(i+1)%n,(i-1)%n}for i in range(n)]
    edges=[(i,j)for i,j in combinations(range(n),2)if 4<=j-i<=n-4]
    H=[[int(j in row)for j in range(n)]for row in base]
    census=Counter()
    for flags in product([0,1],repeat=len(edges)):
        a=[r.copy()for r in base]
        for (i,j),b in zip(edges,flags):
            if b:a[i].add(j);a[j].add(i)
        if any(len(a[i]&a[j])>int(j not in a[i])for i,j in combinations(range(n),2)):continue
        C=[[int(j in row)for j in range(n)]for row in a]
        O,v=marks(57,C,H)
        census[sum(flags),O,v]+=1
    return census
print('length, chords, labelled multiplicity, O, six cyclic coefficients')
values=set()
for n in range(5,10):
    ct=spectrum(n)
    assert sum(ct.values())=={5:1,6:1,7:1,8:7,9:31}[n]
    for (c,o,v),m in sorted(ct.items()):
        values.add(o);print(n,c,m,o,*v)
assert sorted(values)==[1664300,1997136,2329964,2661120,2661968,2662784,2993132,2993964,2994788,2995596]

# Small graph generators from Study 853.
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
def small(q):
    A=build(q);V=range(len(A))
    def circuits(size):
        def visit(path):
            if len(path)==size:
                if path[0] in A[path[-1]] and path[1]<path[-1]:yield tuple(path)
                return
            for y in sorted(A[path[-1]]):
                if y>path[0]and y not in path:yield from visit(path+[y])
        for x in V:yield from visit([x])
    def edge(u,v):return tuple(sorted((u,v)))
    def perim(c):return {edge(i,j)for i,j in zip(c,c[1:]+c[:1])}
    hexes=[perim(c)for c in circuits(6)]
    samples=[next(circuits(k),None) for k in range(5,10)]
    for c in samples:
        if c is None:continue
        E=perim(c)
        C=[[int(j in A[i]) for j in c]for i in c]
        H=[[int(edge(i,j)in E)for j in c]for i in c]
        o,v=marks(q,C,H)
        assert o==2*sum(len(h&E)%2 for h in hexes)
        b={}
        for i,j in combinations(V,2):
            if i in A[j]:continue
            z,=A[i]&A[j]
            b[i,j]=int(edge(i,z)in E)^int(edge(j,z)in E)
        odd=sum(b[i,j]^b[j,k]^b[i,k] for i,j,k in combinations(V,3)
                if (i,j) in b and (i,k)in b and (j,k)in b)
        assert odd==o
        print('Artificial signing, degree / length / odd faces',q,len(c),o)
    assert len(hexes)==(q*q+1)*q*(q-1)**2*(q-2)//12
for d in [3,7]:small(d)

# A separate 56-by-56 test of the local countermodel.
Q=[tuple(map(int,x))for x in "01234567 12045673 20156734 34617250 45701326 56370142 67423015 73562401".split()]
from itertools import product
def table(h,i,x,y):
 u= (h%3)+1 if h in (1,2,3) and i==0 and y==0 else h
 j=(i+1)%3 if h==6 and x==0 and i<3 else i
 return (x+u)%7*8+Q[j][y]
P=[tuple(table(h,i,x,y)for x,y in product(range(7),range(8)))for h,i in product(range(7),range(8))]
def typ(p):
 U=set(range(len(p)));cy=[]
 while U:
  i=min(U);l=[]
  while i in U:
   l.append(i);U.remove(i);i=p[i]
  cy.append(tuple(l))
 return sorted(cy,key=len,reverse=True)
def mul(p,q):return tuple(p[i]for i in q)
def inv(p):return tuple(p.index(i)for i in range(len(p)))
def sig(p):return (len(p)-len(typ(p)))%2
space=list(range(56))
assert list(P[0])==space
for family,bit in [(P,0),(list(zip(*P)),0),(list(zip(*map(inv,P))),1)]:
    assert len(family)==56 and all(sorted(p)==space and sig(p)==bit for p in family)
assert all(p[p[i]]!=i for i in space for p in P[1:])
rtypes=Counter()
for j in space:
    f={p[j]:p.index(j)for p in P}
    g=tuple(f[i]for i in space)
    lengths=tuple(map(len,typ(g)))
    assert lengths.count(1)==1 and g[j]==j and sig(g)==1
    rtypes[lengths[:-1]]+=1
print('56 local rows, columns, inverse columns verified')
print('Cycle types comparing images with preimages',sorted(rtypes.items()))
a=mul(P[8],inv(mul(P[32],P[32])))
b=mul(P[32],mul(P[32],P[48]))
comm=mul(a,mul(b,mul(inv(a),inv(b))))
assert [t for t in typ(comm)if len(t)>1]==[(0,8,1)]
triples=set()
for j in range(7):
    for i in range(8):
        triples.add(frozenset((8*j+i,8*((j+1)%7)+i,8*j+Q[i][1])))
triples.add(frozenset((1,9,7)))
def reach(T):
    U={0}
    while True:
        new=U.union(*(c for c in T if c&U))
        if new==U:return U
        U=new
assert len(reach(triples))==56
assert P[3][3]==1 and P[3][4]==7
print('Commutator',typ(comm)[0],'vertices in connected triple family',len(reach(triples)))
print('PASS. Artificial sign tests and one Latin table do not construct a degree-57 host.')
