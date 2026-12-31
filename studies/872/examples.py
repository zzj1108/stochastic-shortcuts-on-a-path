"""Validate the finite examples for Study 872 (matching records from Study 871). Use Python 3 with assertions."""
from pathlib import Path
from hashlib import sha256
from itertools import combinations
from collections import defaultdict
if not __debug__:raise RuntimeError("Enable assertions")
S=range(56)
alphabet='0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrst'
def read(lines):
    word=next(lines)
    assert len(word)==56 and set(word)==set(alphabet)
    return tuple(map(alphabet.index,word))
def pair(P,i,j,w):
    assert sorted(w)==list(S)
    P[i,j]=tuple(w)
    P[j,i]=tuple(w.index(k)for k in S)
def cases():
    for name,digest in [('old','c2c8aa31d3c114a6446ac928c06fdb7b77c4e064da5b8d36c617ca96c42dd9da'),
                        ('joins','b3b7691097efc2b06a2b541e2c1f479f9ebf92c2f8ea4a61fdef8509a62013e3')]:
        assert sha256(Path(name+'.txt').read_bytes()).hexdigest()==digest
    old,joins,trials=[iter(Path(n+'.txt').read_text().splitlines())for n in ('old','joins','edits')]
    for m in range(3,15):
        idx,b,word=next(old).split();b=int(b)
        assert int(idx)==m
        u,v,w=b,b+1,b+2
        P={}
        for i,j in combinations(range(b),2):pair(P,i,j,read(old))
        z,b0,h0,p0,q0,r0,s0=map(int,next(joins).split())
        assert z==m and b0==b
        for i in (u,v):
            for j in range(b):pair(P,i,j,read(joins))
        pair(P,u,v,read(joins))
        z,side,*seq=map(int,next(trials).split())
        assert z==m and side in [0,1] and len(set(seq))==len(seq) in (2,3)
        Q=P.copy()
        f=list(Q[u+side,h0])
        for i,j in zip(seq,seq[1:]+seq[:1]):f[i]=P[u+side,h0][j]
        pair(Q,u+side,h0,f)
        assert sum(x!=y for e in P if e[0]<e[1] for x,y in zip(P[e],Q[e]))==len(seq)
        yield m,b+2,P,Q,side,seq
    assert not list(old) and not list(joins) and not list(trials)
def graph(P,n):
    G=defaultdict(set)
    def add(i,j):
        G[i].add(j);G[j].add(i)
    for i in range(n):
        add(-100,-i-1)
        for a in S:add(-i-1,i*56+a)
    for (i,j),row in P.items():
        if i<j:
            for a,r in enumerate(row):add(i*56+a,j*56+r)
    assert len(G)==1+57*n and all(len(G[-1-i])==57 for i in range(n))
    return G
from collections import Counter
def fixture(mode):
    G=defaultdict(set)
    def edge(i,j):
        G[i].add(j); G[j].add(i)
    if mode==5:
        for i in range(6):
            edge(i,(i+1)%6);edge(i,6+i%3);edge(6+i%3,9)
    if mode==9:
        for i in range(9):
            edge(i,(i+1)%9);edge(i,9+i%3);edge(9+i%3,12)
    if mode==10:
        for i in range(10):
            edge(i,(i+1)%10);edge(i,10+2*i%5);edge(10+i%5,10+(i+1)%5)
    return G
def hs():
    G={i:set()for i in range(50)}
    def edge(i,j):
     G[i].add(j);G[j].add(i)
    for i in range(5):
     for a in range(5):
      edge(5*i+a,5*i+(a+1)%5)
      edge(25+5*i+a,25+5*i+(a+2)%5)
      for j in range(5):
       edge(i*5+a,25+5*j+(i*j+a)%5)
    for v in G:
     assert len(G[v])==7
     for u in G:
      if u!=v:assert len(G[v]&G[u])==(0 if u in G[v]else 1)
    return G
def routes(G,mu):
    # Independent of the tile list. Follow paths in the original graph.
    def returns(a,parents,reps):
        t=a
        for r in range(reps):
            for parent in parents:
                t=mu[t].get(parent)
                if t is None:return False
            if t==a:return r==reps-1
        return False
    t3=t2=0
    for x in G:
        for a,b,c in combinations(sorted(G[x]),3):
            for y in G[a]-{x}:
                t3+=returns(y,(b,c,a),3)
        # x is least on x,a,b,c,d and a<d. The star order is x,b,d,a,c.
        for a,d in combinations(sorted(y for y in G[x] if y>x),2):
            for b in G[a]:
                if b<=x:continue
                c=mu[b].get(d)
                if c is None or c<=x:continue
                for z in G[x]-{a,d}:
                    t2+=returns(z,(b,d,a,c,x),2)
    assert t3%3==t2%2==0
    return t3//3,t2//2
def cycles(A):
    # A is the graph left after deleting the components of copies.
    c=Counter()
    def visit(p):
        for y in A[p[-1]]:
            if y==p[0] and len(p)>=3 and p[1]<p[-1]:
                assert len(p)>=9
                c[len(p)]+=1
            elif len(p)<10 and y>p[0] and y not in p:
                visit(p+[y])
    for i in A:visit([i])
    return c[9],c[10]
def audit(name,G,complete=False):
    mu={x:{}for x in G}
    for x in G:
        assert x not in G[x]
        for y in G[x]:assert x in G[y]
        for y,z in combinations(G[x],2):
            assert z not in G[y] and z not in mu[y]
            mu[y][z]=x
            mu[z][y]=x
        # Degree and diameter tests for complete hosts are below.
    if complete: assert all(len(mu[v])+len(G[v])+1==len(G) for v in G)
    # Choose one tip and the two cross edges of its hexagon.
    hits=Counter()
    for x in G:
        for a,b in combinations(G[x],2):
            matched=[(c,mu[c][b])for c in G[a] if c!=x and b in mu[c]]
            for (c,d),(e,f) in combinations(matched,2):
                if f in mu[c] and e in mu[d]:
                    t=tuple(sorted((x,a,b,c,d,e,f,mu[c][f],mu[d][e])))
                    hits[t]+=1
    assert all(n==3 for n in hits.values())
    tiles={t:i for i,t in enumerate(sorted(hits))}
    A={i:set() for i in tiles.values()}
    closed=defaultdict(set)
    inv=list(sorted(tiles))
    for t,i in tiles.items():
        p=set(t)
        D={x:len(G[x]&p)for x in t}
        assert len(p)==9 and sorted(D.values())==[2]*3+[3]*6
        tips={x for x in p if D[x]==2}
        for r in tips:
            a,b=tips-{r}
            if b not in mu[a]:continue
            z=mu[a][b]
            assert z not in p
            j=tiles[tuple(sorted(p-{r}|{z}))]
            assert j not in A[i]
            A[i].add(j)
            if z in G[r]:closed[tuple(sorted(p|{z}))].add(i)
    assert all(i in A[j]for i in A for j in A[i])
    if complete:assert all(len(Q)==3 for Q in A.values())
    for p,R in closed.items():
        assert len(R)==10 and all(len(A[i])==3 and A[i]<=R for i in R)
        for i in R:
            a,=set(p)-set(inv[i])
            assert {next(iter(set(p)-set(inv[j]))) for j in A[i]}==G[a]&set(p)
        for i in R:del A[i]
    assert len(A)+10*len(closed)==len(tiles)
    short=cycles(A)
    assert short==routes(G,mu)
    print(name,len(G),len(tiles),len(closed),len(A),sum(map(len,A.values()))//2,*short,flush=True)
    return len(tiles),len(closed),short

if __name__=="__main__":
    print('host vertices tiles copies open_tiles open_edges C9 C10')
    for k in (5,9,10):audit('fixture'+str(k),fixture(k),k==5)
    assert audit('degree7',hs(),True)==(5250,525,(0,0))
    for m,n,P,Q,side,seq in cases():
        if m in [3,14]:
            for k,p in [('orig',P),('edit',Q)]:
                audit(str(m)+k,graph(p,n))
