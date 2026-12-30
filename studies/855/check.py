"""Reproduce Study 855 using standard Python, with assertions enabled."""
from itertools import product, combinations
from collections import Counter
from pathlib import Path
import re
if not __debug__:raise RuntimeError("Enable assertions")
src=Path("P855.lean").read_text()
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
# Variance computation over all multisets, without affine normalisation.
from itertools import combinations_with_replacement as multisets, permutations
F=range(7)
R=(0,1,2,4)
exc={tuple(sorted((u*x+b)%7 for x in R))for u,b in product([1,6],F)}
assert len(exc)==14
for n in range(1,5):
    count=Counter()
    for S in multisets(F,n):
        best=min(n*sum(x*x for x in L)-sum(L)**2
                 for u,c in product(range(1,7),F) for L in [[(u*x+c)%7 for x in S]])
        assert (best>5*n)==(S in exc)
        assert best==35 if S in exc else 4*56*n*n*(448-12*n)>225*56*n*best
        count[best]+=1
    print('Residual size',n,'spread histogram',sorted(count.items()))
for s,weights in [(1,(4,-8,1,-2)),(3,(-2,0,2,-1))]:
    good=[l for l in multisets(R,3) if sum(l)%7==s]
    assert sum(weights)!=0 and all(sum(weights[R.index(i)]for i in l)==0 for l in good)
    print('Forbidden translated sum',s,'triples',good)
Y=[t for t in product(R,repeat=3) if sum(t)%7==0]
assert len(Y)==7 and {tuple(sorted(t))for t in Y}=={(0,0,0),(1,2,4)}

# Search the shift histograms without using the four orbit representatives.
# H must contain the direct support and have the correct total mod 7.
# Single-path loads are counted in units of 14 out of 56.
def search(m):
    for extra in multisets(F,3-m):
        H=tuple(sorted(R+extra))
        S=[s for s in F if all((s+x)%7 in H for x in R)]
        for A,B in multisets(multisets(S,3-m),2):
            if (sum(H)-sum(A)-sum(B))%7:continue
            hits=Counter((s+x)%7 for s in (0,)+A+B for x in R)
            if all(hits[t]<=4*H.count(t) for t in F):
                yield A,B,H

def compatible(m,A,B,H):
    sol=[]
    for x,y in product(permutations(R),Y):
        routes=[x[0]]
        for k in range(3):
            if k < 3-m:
                routes.extend([(x[k+1]+A[k])%7,(y[k]+B[k])%7])
            else:routes.append((x[k+1]+y[k])%7)
        if tuple(sorted(routes))==H: sol.append(x+y)
    return sol
# Independent rejection. Look for a missing marginal or a short covering
# inequality on position events in either of the two directions.
def cut(words):
    columns=[(i,r) for i,r in product(range(7),R)]
    sets=[{j for j,w in enumerate(words) if w[i]==r} for i,r in columns]
    for k in range(1,4):
        for sub in combinations(sets,k):
            if len(set.union(*sub))==len(words):return 'cover'+str(k)
    for a,b in combinations(sets,2):
        if not a&b and any(a|b<=c for c in sets):return 'two-into-one'
    return None
for m,expected in enumerate([10,6,1,1]):
    cases=list(search(m))
    assert len(cases)==expected
    for A,B,H in cases:
        U,V=compatible(m,A,B,H),compatible(m,B,A,H)
        reject=cut(U) or cut(V)
        assert reject
        print('Overlap',m,'shifts',A,B,'target',H,'word counts',len(U),len(V),'cut',reject)
for d in range(5,56):
    for p in range(d+1):
        for q in range(d+1-p):
            # minimum slots, with the zero slot shared
            if (p+q+3)//4+3*((p+3)//4+(q+3)//4)>d:continue
            if d==5 and p+q==4:continue # leftover deterministic
            assert 16+3*(p+q)<=5*d
possible=[(L,E)for L,E in product(range(57),range(1541))
          if 2*E>=280-L and 10*E>=16*56+16*L]
assert min(E for L,E in possible)==128 and [L for L,E in possible if E==128]==[24]
print('Mixed pairs >=128. Equality forces 24 low and 32 high vertices.')
assert 57*128==3*2432 and 3250*2432==7904000
# At equality enumerate the integral count of the shared row by bounding
# each of its entries from both endpoints. A mixed row has counts <=55.
patterns=Counter()
for u,s,t in product([1,-1],F,F):
    X=Counter({x:14 for x in R});X[s]+=56
    Y=Counter({(-u*x)%7:14 for x in R});Y[-t%7]+=56
    lo=[max(0,X[r]-55,Y[r]-55)for r in F]
    hi=[min(55,X[r],Y[r])for r in F]
    if all(a<=b for a,b in zip(lo,hi)) and sum(lo)<=56<=sum(hi):
        assert (s+t)%7==0 and (s or u==-1)
        patterns[u]+=1
        r=next(r for r in R[1:]if r not in {s,t})
        assert X[r]==14 and X[-r%7]==0
assert sum(patterns.values())>0
print('Equality. Feasible marginal types with first core R, by second sign',sorted(patterns.items()))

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

# Every oriented edge of two known smaller Moore graphs. At degree 7 use
# a balanced 3-labelling, at degree 3 use the two column labels.
def grid(q):
    N=build(q);n=q-1;p=3 if q==7 else 2
    edges=0
    for z in range(len(N)):
        for t in N[z]:
            edges+=1
            I=sorted(N[z]-{t});B=sorted(N[t]-{z})
            cells={(i,a):next(iter(N[i]&N[b])) for i in I for a,b in enumerate(B)}
            back={v:w for w,v in cells.items()}
            assert len(back)==n*n
            adj={w:{back[u] for u in N[v] if u in back}for w,v in cells.items()}
            for (i,a),(j,b) in combinations(cells,2):
                assert len(adj[i,a]&adj[j,b])+((i,a)in adj[j,b])==1-(i==j)-(a==b)
            P={(i,j,a):b for (i,a),s in adj.items() for j,b in s}
            P.update({(i,i,a):a for i,a in cells})
            def d(i,j,a):return (P[i,j,a]%p-a%p)%p
            for i in I:
                D=[k for k in I if len({d(i,k,a)for a in range(n)})>1]
                L=sorted(d(i,k,0) for k in D)
                for a in range(n):
                    assert sorted(d(i,k,a)for k in D)==L
                    assert sorted((-d(k,i,a))%p for k in D)==L
                for j in I:
                    if i==j:continue
                    for a in range(n):
                        assert sorted(P[k,i,P[j,k,a]]for k in I if k!=j)==[x for x in range(n)if x!=a]
                        assert (-sum(d(k,i,P[j,k,a]) for k in D)-sum(L)+d(j,i,a)+sum(range(n)))%p==0
    print('Grid, Gram, routes and displacement congruence. Degree',q,'directed edges',edges)
for q in [3,7]:grid(q)

Q=[tuple(map(int,x))for x in "01234567 12045673 20156734 34617250 45701326 56370142 67423015 73562401".split()]
R=[1,2,3,5]
def shift(h,y):
 return R[R.index(h)^(y%4)] if h in R else h
def table(h,i,x,y):
 u=shift(h,y) if i==0 else h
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
delta=[Counter((p[j]//8-j//8)%7 for j in space)for p in P]
assert [i for i,D in enumerate(delta)if len(D)>1]==[8*h for h in R]
assert all(delta[8*h]==Counter({r:14 for r in R})for h in R)
assert sum(56-max(D.values())for D in delta)==168
assert sum(56-D[i//8]for i,D in enumerate(delta))==168
print('Four mixed rows, 168 minimal errors, support',R)
coeff=[2,4,3,5,0,5,2,1]
a=tuple(space)
for i,c in enumerate(coeff):
    g=mul(P[i],mul(P[8],inv(P[i])))
    for _ in range(c):a=mul(g,a)
assert all(a[j]==((j+8)%56 if j%8==0 else j)for j in space)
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
print('PASS. Small graph tests and one Latin table do not construct a degree-57 host.')
