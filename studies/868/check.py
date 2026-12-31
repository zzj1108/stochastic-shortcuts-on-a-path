"""Reproduce Study 868 using standard Python, with assertions enabled."""
from itertools import product, combinations
from collections import Counter
from pathlib import Path
import re
if not __debug__:raise RuntimeError("Enable assertions")
src=Path("P868.lean").read_text()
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
# Reconstruct the prescribed block from the six partner moves.
from itertools import combinations, permutations
from collections import Counter, defaultdict
from ast import literal_eval
def step(x,i=1):
    return x//4*4+(x+i)%4
def packet():
    R=set()
    for z in range(4):
        k=4+2*(z%2)
        a,b,c=k,z,step(z)
        for f in 'LHVLHV':
            R.add((a,b,c))
            if f=='L':a,b=step(b,-1),step(a)
            elif f=='H':b,c=c,b
            else:a,c=c,a
        assert (a,b,c)==(step(k,2),step(z,-1),z)
    return R
R=packet()
def readData(s,t):
    return literal_eval(src.split(s,1)[1].split(t,1)[0].strip())
assert sorted(R)==readData('def block : List Triple :=','def examples')
assert len(R)==24 and all(sum(t)%4==1 for t in R)
assert all(sum(t[j]<4 for j in range(3))==2 for t in R)
assert all(len({(t[i],t[j])for t in R})==24 for i,j in combinations(range(3),2))
def symmetry(P):
    return {t for t in P if tuple(sorted(t))==t and set(permutations(t))<=P}
assert symmetry(R)=={(0,2,7),(1,3,5)}
for j in range(4):
    P={tuple(step(x,j) if x>=4 else x for x in e)for e in R}
    assert {(c,step(a),b)for a,b,c in P}=={tuple(step(x,j+1)if x>=4 else x for x in e) for e in R}
    assert {(b,a,c)for a,b,c in P}=={tuple(step(x//4*4,-x+(2*j+2 if x>=4 else 0))for x in e)for e in P}
H={(b,c)for a,b,c in R if b<c and (a,c,b)in R}
assert len(H)==10 and sum(a<4 and b<4 for a,b in H)==2
print('entries',len(R),'symmetric triples',sorted(symmetry(R)),'H',sorted(H))
A=sorted(R)
def states():
    E=[]
    for t in combinations(range(24),4):
        i=o=0
        for j in t:
            for a,u in enumerate(A[j]):
                if u<4:i |= 1<<(a*4+u)
                else:o |= 1<<(a*4+u-4)
        if i.bit_count()==8 and o.bit_count()==4:E.append((4095-i,o,sum(1<<j for j in t)))
    edges=defaultdict(set)
    for a,b,x in E:edges[a].add(b)
    for a in list(edges):
        T=set(edges[a]);U=list(T)
        while U:
            x=U.pop()
            for b in edges[x]:
                if b not in T:T.add(b);U.append(b)
        edges[a]=T
    B=[(a,b,x) for a,b,x in E if a in edges[b]]
    print('blocks',len(E),len(B))
    return B
def compute():
    B=states();V=[0]*24
    for r,(a,b,t) in enumerate(B):
        for j in range(24):
            if t>>j&1: V[j]|=1<<r
    bad=[0 for _ in B]
    for i,(_,_,t) in enumerate(B):
        for f in range(24):
            if t>>f&1:bad[i]|=V[f]
    def walk(x,w,v):
        if not x:
            yield v;return
        y=V[(x&-x).bit_length()-1]&w
        while y:
            r=(y&-y).bit_length()-1
            y&=y-1
            yield from walk(x^B[r][2],w&~bad[r],v+(r,))
    D=defaultdict(list)
    for t in walk(2**24-1,2**len(B)-1,()):
        a=tuple(sorted(B[r][0]for r in t));b=tuple(sorted(B[r][1]for r in t))
        D[a,b].append(t)
    print('covers',sum(map(len,D.values())),len(D))
    while True:
        xs={x for x,y in D}&{y for x,y in D}
        m={(x,y):v for (x,y),v in D.items()if x in xs and y in xs}
        if len(m)==len(D):break
        D=m
    print('states, edges, covers',len(xs),len(D),sum(map(len,D.values())))
    assert all(len(set(a))==6 for a in xs)
    routes=defaultdict(list)
    for (x,y),w in D.items():
        for t in w:
            routes[x].append({B[r][0]:B[r][1] for r in t})
    xs=sorted(xs)
    triples=[(i,xs.index(tuple(sorted(f.values()))),[x.index(t) for t in sorted(x,key=f.get)])for i,x in enumerate(xs)for f in routes[x]]
    assert sorted(triples)==sorted(readData("def edges : List (Nat × Nat × List Nat) :=","def inv :"))
    S=readData("def states : List Triple :=","def edges :")
    for i,j,p in triples:
        r,b,t=S[i]
        assert sorted(p)==list(range(6)) and r in (4,6) and b in (0,r//2)
        eps=sum(a>z for u,a in enumerate(p) for z in p[u+1:])%2
        assert S[j]==(r,b,(t+1+b*eps)%r)
    print("period coefficients", sorted(Counter((a,b) for a,b,c in S).items()))
    found=set()
    for s in xs:
        z={s}
        for i in range(1,15):
            z={tuple(f[y] for y in x) for x in z for f in routes[tuple(sorted(x))]}
            if i>=3 and s in z:found.add(i)
    assert found=={4,6,8,12}
    print('lengths',sorted(found))
if __name__=='__main__':compute()
def graph(m,word):
    n=4*m;G=defaultdict(set)
    def add(x,y):
        G[x].add(y);G[y].add(x)
    for j in range(3):
        add(-4,j-3)
        for x in range(n):add(j-3,n*j+x)
    for x in range(n):
        add(x,n+step(x));add(x,2*n+x);add(n+x,2*n+x)
    T=[];labels=[set(),set(),set()];allH=set()
    groups=[]
    for i in range(m):
        def idx(x):return (4*i+x)%n
        for k,u in enumerate(sorted(R)):
            a=3*n+24*i+k
            colour=word[k+24*i]
            p=-5-colour
            add(-4,p);add(p,a)
            T.append(tuple(map(idx,u)))
            for j,x in enumerate(T[-1]):
                assert (colour,x) not in labels[j]
                labels[j].add((colour,x));add(x+j*n,a)
        groups.append([set(map(idx,v))for v in sorted(symmetry(R))])
        allH.update(tuple(sorted(map(idx,t)))for t in H)
    assert len(allH)==10*m
    assert len(set(T))==24*m
    assert all(len({(t[i],t[j])for t in T})==len(T)for i,j in combinations(range(3),2))
    g=[s for a in groups for s in a]
    assert all(len(a&b)<=1 for a,b in combinations(g,2))
    assert all(sum(bool(a&b)for b in g if a!=b)==[1,3][i%2]for i,a in enumerate(g))
    return G,groups
def checkLocal(G):
    assert all(x not in G[x] and len(G[x])<=57 for x in G)
    mu={x:{}for x in G}
    for x in G:
        for y,z in combinations(G[x],2):
            assert z not in G[y] and z not in mu[y]
            mu[y][z]=x;mu[z][y]=x
    # An embedded Petersen graph gives this pattern at each possible root.
    for x in G:
        nb=sorted(G[x],key=lambda y:(len(G[y]),y))
        for i,a in enumerate(nb):
            for r,t in combinations(G[a]-{x},2):
                options=[(mu[r][b],mu[t][b])for b in nb[i+1:]if b in mu[r] and b in mu[t]]
                for (p,q),(y,z) in combinations(options,2):
                    assert z not in G[p] or y not in G[q]
    return mu
def checkAcross(G,m,groups,mu):
    n=4*m
    for rows in groups:
        for group in rows:
            for a,b,c in permutations(sorted(group)):
                x=-1;i=a+2*n;u=b+2*n;v=c+2*n
                def point(r,z):return mu[z][r]
                def move(r):return point(point(point(r,v),u),i)
                # From B_a follow actual matches through c,b and back to a.
                r=n+a;t=move(r);w=move(t);z=move(w)
                assert len({r,t,w,z})==4 and w==a and move(z)==r
                for q,k,h,D in [(r,t,z,-2),(w,z,t,-3)]:
                    assert G[point(k,v)]&G[point(h,u)]&G[q]=={D}
                    assert -4 in G[D]
print('length, labels used, peak, vertices, edges, blocked cycles at i, Petersen copies')
for m,b,k in readData('def examples : List Triple :=','def phase ('):
    word=[(k>>(3*i))%8 for i in range(24*m)]
    assert set(word)==set(range(b)) and b==(6 if m in (4,6,8,12) else 7)
    peak=max(Counter(word).values())
    assert peak==4*m-m%2
    G,groups=graph(m,word)
    mu=checkLocal(G)
    checkAcross(G,m,groups,mu)
    print(m,b,peak,len(G),sum(map(len,G.values()))//2,2*m,0)

def extended():
    # Each section starts with m, number of branches, and colour word.
    # Matchings follow in lexicographic order on pairs of branch indices.
    base="0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrst"
    lines=iter(Path("matchings.txt").read_text().splitlines())
    print("complete branch matchings: length, branches, order, edges, Petersen copies")
    for m in range(3,15):
        title=next(lines).split()
        assert int(title[0])==m
        b=int(title[1])
        word=list(map(int,title[2]))
        assert len(word)==24*m and set(word)==set(range(b-3))
        G=defaultdict(set)
        def add(x,y):
            G[x].add(y)
            G[y].add(x)
        for j in range(b):
            add(-100,-1-j)
            for x in range(56):add(-1-j,56*j+x)
        P={}
        for i,j in combinations(range(b),2):
            w=next(lines)
            assert len(w)==56 and set(w)==set(base)
            P[i,j]=list(map(base.index,w))
            for x,y in enumerate(P[i,j]):add(56*i+x,56*j+y)
        assert set(P)==set(combinations(range(b),2))
        assert P[0,1]==[step(x)for x in range(56)]
        assert P[0,2]==P[1,2]==list(range(56))
        occupied=set()
        for i in range(m):
            for j,t in enumerate(sorted(R)):
                a,u,c=[(x+4*i)%(4*m)for x in t]
                D=3+word[24*i+j]
                assert (D,c) not in occupied
                occupied.add((D,c))
                assert P[0,D][a]==P[1,D][u]==P[2,D][c]==c
        assert len(G)==1+57*b and len(G[-100])==b
        assert all(len(G[-1-x])==57 for x in range(b))
        assert all(len(G[x])==b for x in range(56*b))
        checkLocal(G)
        print(m,b,len(G),sum(len(z) for z in G.values())//2,0)
    assert not list(lines)
extended()
