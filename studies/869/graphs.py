"""Check the twelve inputs from Study 868 and the extra branch matches of Study 869."""
from pathlib import Path
from itertools import combinations
from collections import defaultdict
from hashlib import sha256
if not __debug__: raise RuntimeError("Enable assertions")
alphabet="0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrst"
def readp(lines):
    word=next(lines)
    assert len(word)==56 and set(word)==set(alphabet)
    return list(map(alphabet.index,word))
def graph(P,n):
    G=defaultdict(set)
    def add(a,b):
        G[a].add(b)
        G[b].add(a)
    for i in range(n):
        add(-100,-i-1)
        for r in range(56):add(-i-1,i*56+r)
    for (i,j),a in P.items():
        for r,z in enumerate(a):add(56*i+r,56*j+z)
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
        for i,a in enumerate(nb):
            for r,t in combinations(G[a]-{x},2):
                choices=[(b,mu[r][b],mu[t][b])for b in nb[i+1:]if b in mu[r] and b in mu[t]]
                for (b,p,q),(c,y,z) in combinations(choices,2):
                    if z in G[p] and y in G[q]:
                        S=frozenset((x,a,b,c,r,t,p,q,y,z))
                        assert len(S)==10 and all(len(S&G[h])==3 for h in S)
                        found[S]+=1
    assert all(k==10 for k in found.values())
    return set(found)
def count(G):return sum(len(l)for l in G.values())//2
def verify():
    assert sha256(Path('old.txt').read_bytes()).hexdigest()=='c2c8aa31d3c114a6446ac928c06fdb7b77c4e064da5b8d36c617ca96c42dd9da'
    old=iter(Path('old.txt').read_text().splitlines())
    aux=iter(Path('joins.txt').read_text().splitlines())
    print('m b axis U0 U1 V0 V1 order beforeEdges beforeP afterEdges afterP forcedRows')
    for m in range(3,15):
        tag,b,word=next(old).split()
        b=int(b)
        assert int(tag)==m
        P={a:readp(old)for a in combinations(range(b),2)}
        m2,b2,i,x,t,a,c=map(int,next(aux).split())
        assert (m,b)==(m2,b2) and i in range(b) and x!=t and a!=c
        u,v=b,b+1
        for k in (u,v):
            for j in range(b):P[k,j]=readp(aux)
        G=graph(P,b+2)
        assert len(G)==1+57*(b+2)
        before=audit(G)
        assert not before, (m,before)
        assert P[u,i][x]==P[v,i][c] and P[u,i][t]==P[v,i][a]
        # Only old children in the interiors of the short paths.
        def choices(r):
            T={d for d in G[56*u+r] if 0<=d<56*b}
            T=T|{z for d in T for z in G[d] if 0<=z<56*b}
            return [y for y in range(56)if not G[56*v+y]&T]
        assert choices(x)==[a] and choices(t)==[c]
        forced=sum(len(choices(w))==1 for w in range(56))
        P[u,v]=readp(aux)
        assert P[u,v][x]==a and P[u,v][t]==c
        H=graph(P,b+2)
        result=audit(H)
        S=frozenset((-100,-i-1,-u-1,-v-1,56*u+x,56*u+t,56*v+a,56*v+c,
                     56*i+P[u,i][x],56*i+P[u,i][t]))
        assert result=={S},(m,result)
        print(m,b,i,x,t,a,c,len(G),count(G),len(before),count(H),len(result),forced,flush=True)
    assert not list(aux) and not list(old)
if __name__=='__main__':verify()
