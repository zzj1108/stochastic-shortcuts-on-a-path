"""Validate the finite examples for Study 871. Use Python 3 with assertions."""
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
def audit(G):
    mu={x:{}for x in G}
    for x in G:
        assert x not in G[x] and len(G[x])<=57
        for y,z in combinations(G[x],2):
            assert z not in G[y] and z not in mu[y]
            mu[y][z]=x
            mu[z][y]=x
    found=defaultdict(int)
    for x in G:
        nb=sorted(G[x],key=lambda y:(len(G[y]),y))
        for i,a in enumerate(nb[:-2]):
            later=nb[i+1:]
            for r,t in combinations(G[a]-{x},2):
                mr,mt=mu[r],mu[t]
                choices=[(b,mr[b],mt[b])for b in later if b in mr and b in mt]
                for (b,p,q),(c,y,z) in combinations(choices,2):
                    if z in G[p] and y in G[q]:
                        C=frozenset((x,a,b,c,r,t,p,q,y,z))
                        assert len(C)==10 and all(len(C&G[h])==3 for h in C)
                        found[C]+=1
    assert all(k==10 for k in found.values())
    return set(found)

def verify():
    print('m branches vertices oldP editedP changed_rows external_vertex_bound external_branch_bound')
    for m,k,P,Q,side,seq in cases():
        G=graph(P,k)
        H=graph(Q,k)
        assert G.keys()==H.keys()
        assert all(G[x]==H[x] for x in G if x<0)
        old=audit(G)
        escape=audit(H)
        assert len(old)==1 and -100 in next(iter(old)) and not escape
        assert sum(G[x]!=H[x] for x in G)==2*len(seq)
        assert sum(len(G[x]-H[x]) for x in G)==2*len(seq)
        print(m,k,len(G),len(old),len(escape),len(seq),708-32*k,30-k,flush=True)
if __name__=='__main__':verify()
