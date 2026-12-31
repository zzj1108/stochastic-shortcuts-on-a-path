"""Validate the finite examples for Study 870. Use Python 3 with assertions."""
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
    old,joins,trials=[iter(Path(n+'.txt').read_text().splitlines())for n in ('old','joins','trials')]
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
        tag=list(map(int,next(trials).split()))
        h,p,q,r,s,g,a,d,i,j,k=tag
        assert h==h0 and {(p,r),(q,s)}=={(p0,r0),(q0,s0)}
        assert k in range(b)
        L=P.copy()
        pair(L,v,k,read(trials))
        for t in range(b):pair(L,w,t,read(trials))
        for t in (u,v):pair(L,t,w,read(trials))
        alt1=read(trials);alt2=read(trials)
        yield m,b,P,Q,L,tag,alt1,alt2,side,seq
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
def options(P,b,u,v,x):
    B=range(b)
    forbidden=[{P[u,i][x]}|{P[j,i][P[u,j][x]]for j in B if j!=i} for i in B]
    return {y for y in S if not any(P[v,i][y] in forbidden[i] for i in B)}
def verify():
    print('m old changed_rows escapeP pairUV pairUW pairVW otherUW fullP joint_order full_edges')
    for m,b,P,Q,L,tag,F1,F2,side,seq in cases():
        u,v,w=b,b+1,b+2
        h,p,q,r,s,g,a,d,i,j,k=tag
        assert not audit(graph(Q,b+2))
        assert options(L,b,u,v,p)=={r,g} and options(L,b,u,v,q)=={s}
        assert options(L,b,u,w,p)=={a,d}
        assert L[u,h][p]==L[v,h][s] and L[u,h][q]==L[v,h][r]
        assert L[v,i][g]==L[w,i][a] and L[v,j][g]==L[w,j][d] and i!=j
        assert L[u,v][p]==r and L[u,v][q]==s and F1[p]==g and F1[q]==s
        assert {L[u,w][p],F2[p]}=={a,d}
        # Keep all three attached branches even when only one pair is joined.
        for x,y,f in [(u,v,F1),(u,w,L[u,w]),(v,w,L[v,w]),(u,w,F2)]:
            M={e:R for e,R in L.items() if min(e)<b}
            pair(M,x,y,f)
            assert not audit(graph(M,b+3))
        G=graph(L,b+3)
        result=audit(G)
        support=frozenset((-100,-u-1,-v-1,-h-1,u*56+p,u*56+q,v*56+r,v*56+s,
                           h*56+L[u,h][p],h*56+L[u,h][q]))
        assert result=={support}
        print(m,b,len(seq),0,0,0,0,0,len(result),len(G),sum(map(len,G.values()))//2,flush=True)
if __name__=='__main__':verify()
