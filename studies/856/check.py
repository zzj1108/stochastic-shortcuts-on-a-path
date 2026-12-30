"""Reproduce Study 856 using standard Python, with assertions enabled."""
from itertools import product, combinations
from collections import Counter
from pathlib import Path
import re
if not __debug__:raise RuntimeError("Enable assertions")
src=Path("P856.lean").read_text()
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
from itertools import permutations
R=(0,1,2,4);F=range(7); P=list(permutations(R))
cuts=[
(1,1,(0,2,3,6),["2330012","2012120","1202013","1122300","2023131","1010110","1122033","4200314","2053164"]),
(-1,1,(1,2,4,4),["3120201","0122312","0121010","0200111","2332110","0312223","3131202","5310420"]),
(-1,3,(1,2,4,5),["3210210","0122312","1111000","0012312","0111010","0301122","0422233","0263041"])]
covers=[
("024","025",5,[(0,2,2),(1,4,1),(2,0,1),(2,2,2),(4,1,2),(4,4,2),(5,0,2),(6,1,2),(6,2,2),(7,0,1),(7,1,1),(7,2,1)]),
("056","556",2,[(1,4,1),(2,4,1),(3,4,1),(6,0,1),(6,4,1),(7,0,1),(7,2,1)]),
("113","116",1,[(2,1,1),(7,1,1),(7,2,1)]),
("145","145",12,[(0,1,5),(0,2,5),(1,0,2),(2,4,1),(3,4,1),(4,1,3),(4,2,5),(5,1,6),(5,2,4),(5,4,3),(6,0,2),(6,2,6),(7,0,1),(7,1,3)]),
("344","234",4,[(0,0,3),(0,4,1),(3,0,2),(3,1,1),(4,2,1),(5,0,2),(5,4,1),(6,1,2),(6,4,1),(7,4,1)])]

# The full multiset search uses unpacked digits throughout.
from itertools import combinations_with_replacement as multisets
def hist(s,A):return Counter((a+s*b)%7 for a,b in product(A,R))
for sig,h,expected,weights in cuts:
    admissible=[m for m in multisets(F,4) if (sum(m)-4*h)%7==0]
    assert len(admissible)==30
    Q=[tuple((x-sig*y)%7 for x,y in zip(R,p))for p in P]
    floors=[]
    for w in weights:
        cost=lambda v:sum(int(w[x])for x in v)
        floor=min(map(cost,Q))
        floors.append(floor)
        admissible=[m for m in admissible if cost(m)>=floor]
    assert admissible==[expected]
    print('sign, h, assignment floors, N',sig,h,floors,expected)
    cases=[]
    for A,B in product(multisets(F,3),repeat=2):
        counts=hist(1,A)+hist(-sig,B)+Counter(expected)
        if any(counts[t]%4 for t in F):continue
        assert counts==Counter({t:4 for t in F})
        cases.append((''.join(map(str,A)),''.join(map(str,B))))
    assert cases==([(a,b)for a,b,k,T in covers] if sig==1 else [])
    print('surviving shifts among 7056 ordered pairs',cases)
for (a,b,k,terms),size in zip(covers,[46,52,48,40,52]):
    A=tuple(map(int,a));B=tuple(map(int,b))
    # Permute the four remaining outputs to recover y from x.
    words=set()
    for x in P:
        part={(x[j]+A[j])%7 for j in range(3)}
        if len(part)!=3:continue
        for q in permutations(set(F)-part):
            y=tuple((v-u)%7 for v,u in zip(B+(x[3],),q))
            if set(y)<=set(R):words.add(x+y)
    assert len(words)==size and all(sum(w[4:])%7==6 for w in words)
    cost=lambda w:sum(c for j,v,c in terms if w[j]==v)
    m=min(map(cost,words));c=sum(t[2]for t in terms)
    assert all(0<=j<8 and v in R for j,v,_ in terms)
    assert m>=k and 14*c < 56*k
    print('A, B, words, minimum score, predicted total, required total',a,b,len(words),m,14*c,56*k)

# Arithmetic around the degree bound. Test each feasible number of high
# vertices of degree >=8 among the four neighbours after missing a hub.
for L in range(10,57):
    for X in range(L-9):
        for b in range(5):assert 3*b+3>X or 2*L+3>22+X+2*b
        if X>0 and 2*L+1>22+X:continue
        assert X<=1 and 9+X<L and 6*L*(L-7)>16*L+20*X
for d in range(5,56):
    for l in range(d+1):
        if (d==5 and l>3) or (d<8 and l>4):continue
        assert l<=d-2+2*(d>=8)
        if d<=6:assert 3*l*(l-1)<=4*l+20*(d-5)+6*(d==5 and l==3)
assert 136*57==3*2584 and 3250*2584==8398000
print('Degree sums below 272 excluded from the stated incidence inputs')

# Five readings for every possible x -> y -> z with y != x.
U=range(56)
def label(t,a):
    x,y=a%7,a//7
    return (x+(t*t if y==7 else t*y))%7
panels=[[label(t,x)for x in U]for t in F]
for p in panels:assert sorted(Counter(p).values())==[8]*7
for t,u in combinations(F,2):
    c=Counter(zip(panels[t],panels[u]))
    assert Counter(c.values())==Counter({1:42,2:7})
    assert {(b-a)%7 for (a,b),n in c.items()if n==2}=={(u*u-t*t)%7}
votes=Counter()
for x,y,z in product(U,repeat=3):
    if x==y:continue
    h=sum(p[x]==p[z] and p[x]!=p[y]for p in panels[:5])
    assert (h>=3)==(z==x)
    votes[z==x,h]+=1
print('Five-panel histogram by return status',sorted(votes.items()))
# A fixed base labelling. The updated colour at x is that of the swap partner.
p=panels[0]
for x in [0]:
    for y,z in product(U,repeat=2):
        if x==y:continue
        flags=[]
        for v in U:
            if p[x]==p[v]:continue
            def changed(r):return p[v] if r==x else p[x] if r==v else p[r]
            flags.append(changed(x)==changed(z) and changed(x)!=changed(y))
        assert (sum(flags)>=41 if z==x else sum(flags)<=7)
print('Swap tests for representative starting column passed')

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

def host(q):
    N=build(q);seen=Counter();raw=0
    for z in range(len(N)):
        for t in N[z]:
            I=sorted(N[z]-{t});B=sorted(N[t]-{z})
            cells={(i,a):next(iter(N[i]&N[a]))for i in I for a in B}
            for i,j in combinations(I,2):
                T={a:next(b for b in B if cells[j,b]in N[cells[i,a]])for a in B}
                raw+=sum(T[T[a]]==a for a in B)
                for a,b in combinations(B,2):
                    V=frozenset([z,t,i,j,a,b,cells[i,a],cells[i,b],cells[j,a],cells[j,b]])
                    cubic=len(V)==10 and all(len(V&N[x])==3 for x in V)
                    assert cubic==(T[a]==b and T[b]==a)
                    if cubic:seen[V]+=1
    assert all(n==30 for n in seen.values()) and raw==60*len(seen)
    print('Small host degree, Petersen sets, directed-edge endpoint total',q,len(seen),raw)
for q in (3,7):host(q)

# Simultaneous example. The first-coordinate relabelling is a single fixed
# conjugation, so bijections, Latin structure and transport signs are preserved.
Q=[tuple(map(int,p))for p in "01234567 12045673 20356714 35710246 47162350 54607132 63471025 76523401".split()]
def switches(rows):
    return [tuple(map(int,p))for p in rows.split()]+[tuple(range(8))]*5
I=switches('23560147 23014567')
J=switches('23470156 23014567')
K=switches('01452367 01672345')
def g(h,i,a):
    x,y=a%7,a//7
    return 7*K[h][Q[I[x][i]][J[h][y]]]+(x+h)%7
def sign(l):return sum(x>y for i,x in enumerate(l)for y in l[i+1:])%2
def relabel(a):return 7*(a//7)+((1+(a//7==0))*a)%7
psi=tuple(relabel(a)for a in U)
assert sorted(psi)==list(U) and sign(psi)==0
maps=[tuple(g(h,i,a)for a in U)for h,i in product(range(7),range(8))]
inv=[tuple(w.index(a)for a in U)for w in maps]
for L,s in [(maps,0),(zip(*maps),0),(zip(*inv),1)]:
    assert all(sorted(w)==list(U) and sign(w)==s for w in L)
def rel(i,j):return tuple(maps[j][a]for a in inv[i])
for i in U:
    square=[rel(i,j)for j in U]
    for L,s in [(square,0),(zip(*square),0), (zip(*(rel(j,i) for j in U)),1)]:
        assert all(sorted(w)==list(U) and sign(w)==s for w in L)
for i,j in combinations(U,2):
    w=rel(i,j);v=rel(j,i)
    assert all(w[v[a]]==a and w[w[a]]!=a for a in U)
    for p in panels:
        assert len({(p[psi[w[a]]]-p[psi[a]])%7 for a in U})>1
assert rel(1,2)[rel(0,1)[0]]==rel(0,2)[0]
print('56 simultaneous squares, three sign directions, all 1540 pairs mixed on each of seven panels, zero transpositions')
print('The model fails the distinct-route test. No degree-57 host is asserted.')
