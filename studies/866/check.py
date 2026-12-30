"""Reproduce Study 866 using standard Python, with assertions enabled."""
from itertools import product, combinations
from collections import Counter
from pathlib import Path
import re
if not __debug__:raise RuntimeError("Enable assertions")
src=Path("P866.lean").read_text()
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
# The binary program is recomputed from inequalities, independent of the stored integer.
masks=[sum(1<<r for r in A)for A in [(0,4,5,7,8),(0,1,2,3,4),(0,1,5,6,7)]]
edges=[(x%256,x//2,3*(x%2)-1) for x in range(512) if all(x&m for m in masks)]
d=[0]*256
for i in range(257):
    prev=d.copy()
    for a,b,w in reversed(edges):
        d[b]=min(d[b],prev[a]+w)
    if prev==d:break
else:raise ValueError("no feasible potential")
d=[v-min(d)for v in d]
assert max(d)<=7 and all(1+d[b]<=1+w+d[a]for a,b,w in edges)
assert int(re.search(r'\((\d{100,}) >>>',src)[1])==sum(v*8**i for i,v in enumerate(d))
print("ordinary transitions",len(edges),"of 512, potential range",min(d),max(d))
legal=[w for w in range(4096) if all(((w*4097)>>i)&masks[0]for i in range(12))]
assert min(x.bit_count()for x in legal)==4
print("four-orbit test",len(legal),"of 4096 words pass, minimum cost 4")

def turn(E,s):return {(c,s[a],b) for a,b,c in E}
def test(E,s):
    R=set(s);j={b:a for a,b in s.items()};N=len(s)
    assert all(s[a]!=a for a in R) and set(j)==R
    def reading(A):
        pr={(a,b) for a in R for b in R-{a,s[a]}}
        assert len(A)==len(pr)==N*(N-2)
        assert {(a,b)for a,b,c in A}=={(a,c)for a,b,c in A}=={(c,b)for a,b,c in A}==pr
        h={(b,c)for a,b,c in A if (a,c,b) in A}
        assert all((c,b) in h for b,c in h)
        return h
    F=turn(E,s);G=turn(F,s)
    assert turn(G,s)=={(s[a],s[b],s[c])for a,b,c in E}
    H=reading(E);W=reading(F);V=reading(G)
    assert W=={(s[a],b)for a,b,c in E if (j[b],s[a],c) in E}
    assert V=={(s[c],s[a])for a,b,c in E if (c,b,a) in E}
    # Reversing the ordered flag exchanges the first two coordinates.
    assert {(a,c)for a,b,c in E if (c,b,a) in E}=={(j[x],j[y])for x,y in V}
    D=[Counter(a for a,b in t)for t in [H,V,W]]
    counts=tuple(len(t)//2 for t in [H,V,W])
    if all(s[s[z]]!=z for z in R):
        assert sum(counts)*2<=N*(3*N-10)
        for z in R:
            word=[];v=z
            for _ in range(4):
                word.extend((D[0][v]<N-3,D[1][s[v]]<N-3,D[2][s[v]]<N-3))
                v=s[v]
            for i in range(3):
                w=sum((1<<j) for j in range(9) if word[i+j])
                assert w&masks[0] and (v==z or (w&masks[1] and w&masks[2]))
    return counts
seeds=[(0, 16, 38), (0, 7, 32), (0, 8, 43), (0, 20, 26), (0, 12, 27), (0, 6, 36), (0, 34, 44), (0, 18, 47), (0, 30, 50), (0, 10, 37), (0, 14, 42), (0, 29, 46), (0, 25, 45), (0, 5, 49), (0, 9, 39), (0, 28, 41), (0, 15, 51), (0, 23, 33), (0, 2, 19), (0, 11, 17), (0, 13, 21), (2, 5, 26), (2, 18, 36), (1, 26, 34), (1, 18, 38), (1, 27, 42), (1, 37, 50), (2, 14, 35), (1, 10, 52), (2, 15, 27), (2, 11, 54), (2, 28, 39), (2, 7, 21), (2, 47, 51), (2, 13, 53), (2, 23, 55), (2, 6, 46), (1, 22, 33), (1, 9, 19), (1, 17, 45), (1, 5, 39), (1, 12, 35), (1, 43, 55), (1, 14, 36), (1, 7, 54), (1, 15, 28), (1, 23, 30), (1, 20, 53), (1, 3, 6), (5, 15, 55), (6, 39, 47), (4, 53, 55), (3, 7, 27), (5, 14, 31), (3, 12, 31), (4, 21, 39), (4, 6, 31), (4, 12, 28), (3, 5, 52), (4, 14, 45), (3, 20, 45), (3, 22, 28), (4, 22, 46), (5, 38, 46), (3, 14, 19), (3, 30, 37), (3, 11, 21), (3, 29, 53)]
def double():
    R=set(range(56));s={z:4*(z//4)+(z+1)%4 for z in R}
    k={z:(z//4*4+4)%56 for z in R}
    triples=[tuple((x+8*i)%56 for x in row)for row in seeds for i in range(7)]
    pairs=Counter(tuple(sorted(e)) for t in triples for e in combinations(t,2))
    missing={tuple(sorted((z,b))) for z in R for b in [s[z],k[z]]}
    assert len(missing)==112 and len(triples)==476
    assert pairs==Counter(set(combinations(range(56),2))-missing)
    E={p for t in triples for p in permutations(t)}
    for z in R:
        t=s[z];a=k[z]
        E.update([(t,z,a),(a,z,t),(t,a,z)])
    r=test(E,s)
    assert r==(1484,1484,35)
    print("two simultaneous critical readings, counts H V W",r,"swaps",sum(s[s[z]]==z for z in R)//2)
double()

core16=[(0, 2, 15), (0, 3, 4), (0, 4, 3), (0, 5, 2), (0, 6, 5), (0, 7, 8), (0, 8, 6), (0, 9, 13), (0, 10, 7), (0, 11, 12), (0, 12, 9), (0, 13, 14), (0, 14, 11), (0, 15, 10), (1, 0, 4), (1, 3, 5), (1, 4, 0), (1, 5, 8), (1, 6, 10), (1, 7, 12), (1, 8, 13), (1, 9, 14), (1, 10, 15), (1, 11, 3), (1, 12, 11), (1, 13, 7), (1, 14, 9), (1, 15, 6), (2, 0, 5), (2, 1, 4), (2, 4, 1), (2, 5, 0), (2, 6, 15), (2, 7, 9), (2, 8, 10), (2, 9, 12), (2, 10, 6), (2, 11, 13), (2, 12, 14), (2, 13, 8), (2, 14, 7), (2, 15, 11), (3, 1, 11), (3, 2, 10), (3, 4, 15), (3, 5, 6), (3, 6, 9), (3, 7, 4), (3, 8, 14), (3, 9, 7), (3, 10, 2), (3, 11, 1), (3, 12, 13), (3, 13, 5), (3, 14, 12), (3, 15, 8), (4, 0, 1), (4, 1, 2), (4, 2, 7), (4, 3, 0), (4, 6, 12), (4, 7, 14), (4, 8, 15), (4, 9, 3), (4, 10, 13), (4, 11, 8), (4, 12, 6), (4, 13, 11), (4, 14, 10), (4, 15, 9), (5, 0, 6), (5, 1, 3), (5, 2, 14), (5, 3, 1), (5, 6, 0), (5, 7, 2), (5, 8, 12), (5, 9, 15), (5, 10, 11), (5, 11, 9), (5, 12, 7), (5, 13, 10), (5, 14, 8), (5, 15, 13), (6, 0, 8), (6, 1, 15), (6, 2, 11), (6, 3, 9), (6, 4, 13), (6, 5, 12), (6, 8, 0), (6, 9, 10), (6, 10, 14), (6, 11, 5), (6, 12, 4), (6, 13, 2), (6, 14, 3), (6, 15, 1), (7, 0, 10), (7, 1, 13), (7, 2, 8), (7, 3, 15), (7, 4, 2), (7, 5, 14), (7, 8, 9), (7, 9, 11), (7, 10, 0), (7, 11, 4), (7, 12, 3), (7, 13, 1), (7, 14, 5), (7, 15, 12), (8, 0, 7), (8, 1, 5), (8, 2, 6), (8, 3, 12), (8, 4, 11), (8, 5, 1), (8, 6, 13), (8, 7, 0), (8, 10, 3), (8, 11, 14), (8, 12, 10), (8, 13, 4), (8, 14, 15), (8, 15, 2), (9, 0, 12), (9, 1, 14), (9, 2, 5), (9, 3, 6), (9, 4, 8), (9, 5, 3), (9, 6, 11), (9, 7, 13), (9, 8, 4), (9, 11, 2), (9, 12, 0), (9, 13, 15), (9, 14, 1), (9, 15, 7), (10, 0, 15), (10, 1, 6), (10, 2, 12), (10, 3, 13), (10, 4, 14), (10, 5, 7), (10, 6, 1), (10, 7, 3), (10, 8, 2), (10, 9, 5), (10, 12, 8), (10, 13, 9), (10, 14, 4), (10, 15, 0), (11, 0, 14), (11, 1, 12), (11, 2, 13), (11, 3, 10), (11, 4, 7), (11, 5, 9), (11, 6, 3), (11, 7, 15), (11, 9, 2), (11, 10, 5), (11, 12, 1), (11, 13, 6), (11, 14, 0), (11, 15, 4), (12, 0, 11), (12, 1, 7), (12, 2, 9), (12, 3, 8), (12, 4, 10), (12, 5, 15), (12, 6, 14), (12, 7, 1), (12, 8, 3), (12, 9, 6), (12, 10, 4), (12, 11, 0), (12, 14, 2), (12, 15, 5), (13, 0, 9), (13, 1, 8), (13, 2, 4), (13, 3, 7), (13, 4, 6), (13, 5, 11), (13, 6, 2), (13, 7, 10), (13, 8, 1), (13, 9, 0), (13, 10, 12), (13, 11, 15), (13, 12, 5), (13, 15, 3), (14, 0, 13), (14, 1, 9), (14, 2, 3), (14, 3, 11), (14, 4, 12), (14, 5, 10), (14, 6, 4), (14, 7, 5), (14, 8, 7), (14, 9, 1), (14, 10, 8), (14, 11, 6), (14, 12, 2), (14, 13, 0), (15, 0, 2), (15, 1, 10), (15, 2, 0), (15, 3, 14), (15, 4, 9), (15, 5, 13), (15, 6, 8), (15, 7, 11), (15, 8, 5), (15, 9, 4), (15, 10, 1), (15, 11, 7), (15, 13, 3), (15, 14, 6)]
core8=[(0, 2, 6), (0, 3, 4), (0, 4, 3), (0, 5, 7), (0, 6, 2), (0, 7, 5), (1, 0, 7), (1, 3, 5), (1, 4, 6), (1, 5, 3), (1, 6, 4), (1, 7, 0), (2, 0, 4), (2, 1, 7), (2, 4, 5), (2, 5, 6), (2, 6, 0), (2, 7, 1), (3, 1, 6), (3, 2, 5), (3, 4, 1), (3, 5, 2), (3, 6, 7), (3, 7, 4), (4, 0, 6), (4, 1, 2), (4, 2, 7), (4, 3, 0), (4, 6, 1), (4, 7, 3), (5, 0, 1), (5, 1, 3), (5, 2, 4), (5, 3, 7), (5, 4, 0), (5, 7, 2), (6, 0, 5), (6, 1, 4), (6, 2, 3), (6, 3, 1), (6, 4, 2), (6, 5, 0), (7, 0, 2), (7, 1, 5), (7, 2, 0), (7, 3, 6), (7, 5, 1), (7, 6, 3)]
def positive():
    # A 16-row partial Latin table and five disjoint 8-row tables.
    E=set(core16)
    s=dict(enumerate([1,2,3,0,5,4,7,6,9,10,11,8,13,14,15,12]))
    def put(p,b,x):return 16+4*(5*p+b)+x
    for b in range(5):
        def tr(y):return put(y//4,b,y%4)
        E.update(tuple(tr(z)for z in t)for t in core8)
        for j in range(8):s[tr(j)]=tr((j//4)*4+(j+1)%4)
    for p in range(2):
        for a,b in permutations(range(5),2):
            c=3*(a+b)%5
            for x,y in product(range(4),repeat=2):
                E.add((put(p,a,x),put(p,b,y),put(p,c,(-x-y)%4)))
    for d in range(4):
        for a in range(5):
            b=(a+d+1)%5
            for x,y in product(range(4),repeat=2):
                E.update(permutations((4*d+x,put(0,a,y),put(1,b,(-x-y)%4))))
    h=test(E,s)
    j={b:a for a,b in s.items()}
    for a,b,c in E:
        if (a in [0,1] or c in [0,1]) and s[c]!=a:assert (c,b,a) in E
        if (b in [0,1] or c in [0,1]) and s[b]!=c:assert (a,c,b) in E
        if (s[a]==3 or b==3) and s[s[a]]!=b:assert (j[b],s[a],c) in E
    assert [z for z in range(56)if s[s[z]]==z]==[4,5,6,7]
    assert (4,0,1) in E and s[4]==5 and s[5]==4
    print("local five-position test at 0, counts H V W",h,"swaps",2)
positive()

def host(degree):
    N=build(degree)
    def mu(a,b):
        m=N[a]&N[b]
        assert len(m)==1 and a!=b and b not in N[a]
        return next(iter(m))
    tot=anchors=0
    copies=Counter()
    # Use actual vertices at each of the three roots, rebuilding each view.
    for x in range(len(N)):
        for i,u,v in permutations(sorted(N[x]),3):
            R=N[i]-{x}
            U={r:mu(u,r)for r in R}
            V={r:mu(v,r)for r in R}
            s={r:next(t for t in R if U[t] in N[V[r]])for r in R}
            j={b:a for a,b in s.items()}
            def raw(y,r,A,B,C):
                l={a:z for z in r for a in N[C[z]]-{y}}
                return {(a,b,l[mu(A[a],B[b])]) for a,b in product(r,repeat=2)
                        if a!=b and B[b] not in N[A[a]]}
            E=raw(i,R,V,U,{r:r for r in R})
            assert turn(E,s)==raw(u,R,{r:r for r in R},{b:V[j[b]] for b in R},U)
            assert turn(turn(E,s),s)==raw(v,R,U,{r:j[r]for r in R},{r:V[j[r]]for r in R})
            assert {(b,a,c)for a,b,c in E}==raw(i,R,U,V,{r:r for r in R})
            h=test(E,s);anchors+=sum(h);tot+=1
            for z in R:
                t=s[z]
                if s[t]==z and z<t:
                    w=[i,x,z,t,u,v,U[z],V[z],U[t],V[t]]
                    assert len(set(w))==10
                    assert {(r,b) for r,b in combinations(range(10),2)if w[b] in N[w[r]]}=={
                        (0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),
                        (4,6),(6,9),(5,9),(5,7),(7,8),(4,8)}
                    copies[tuple(sorted(w))]+=1
    assert all(cnt==60 for cnt in copies.values())
    print("host degree",degree,"ordered readings",tot,"records over three views",anchors,"copies",len(copies))
host(3)
host(7)
