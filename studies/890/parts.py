"""Generate the packet census and the cycle list for P890.lean."""
from grid import *
from collections import defaultdict
from itertools import permutations
from functools import lru_cache
L=list(S)
def number(m):
    while m:
        t=m & -m
        yield t.bit_length()-1
        m-=t
def matrix(f):
    return [sum(1<<j for j,q in enumerate(L) if f(p,q))for p in L]
A=matrix(comp)
W=matrix(relaxed)
def pt(p):return 32*p[0]+p[1]
def common_bits(p,q):return A[pt(p)]&A[pt(q)]
T=[common_bits(*n) for n in nodes]
G=[set(j for j in adj[i] if all(T[i]>>pt(p)&1 for p in nodes[j]))for i in range(len(nodes))]
roots=[j for j,((x,i),(y,h))in enumerate(nodes)if x==0 and i<8 and y in (12,18)]
def decompose(T):
 return [(x,k)for j in T for x,k in nodes[j]]
def families(path,P,M):
 yield path,M
 while P:
    j=P.pop()
    yield from families(path+[j],P&G[j],M&T[j])
def graphs():
 for i in roots:
    yield from families([i],G[i].copy(),T[i])
def join(p,q):return (A[pt(p)]>>pt(q))&1
def triads():
 # all three full sharing a triple
 for x in V:
    for i in range(16,32):
        y,z=links(x,i)
        for j in range(32):
            if not join((x,i),(y,j)):continue
            for h in range(32):
                if not (join((y,j),(z,h))and join((x,i),(z,h))):continue
                yield (tuple(sorted([x,y,z])),tuple(sorted([(x,i),(y,j),(z,h)])))
 # two full pointing to a third
 for x in V:
    W=[(y,j)for y,j in incoming(x)]
    for p,q in combinations(W,2):
        if join(p,q):yield (tuple(sorted([x,p[0],q[0]])),tuple(sorted([p,q])))
B=sorted(set(triads()))
def cells(C):return sum(1<<i for i in C)
def agree33(b1,b2):
 X,Y=b1;W,Z=b2
 return set(X).isdisjoint(W) and all(join(p,q)for p in Y for q in Z)
def fits(b,M,end):
    return set(b[0]).isdisjoint(end) and all((M>>pt(p))&1 for p in b[1])
def classB(b):return len(b[1]),sum(i<16 for x,i in b[1])
def pure(b):return classB(b)==(3,0)
def indices(M,end):
 return [j for j,b in enumerate(B) if fits(b,M,end)]
def mask1(b):
    a=(1<<1152)-1
    for p in b[1]:a&=A[pt(p)]
    return a
def norm(x,d,i):
 y=shift(x,-(d//6),-(d%6))
 return y%6*6+y//6 if i else y
def normB(b):
 W=[]
 for d,j in b[1]:
    i=not axisV(j)
    W.append((tuple(sorted(norm(x,d,i)for x in b[0])),tuple(sorted((norm(x,d,i),v^8 if i else v)for x,v in b[1]))))
 return min(W)
R=sorted(set(normB(b)for b in B if not pure(b)))

def allset(pool,m,path=()):
    # Include each prefix at or above threshold, even if extendible.
    if m<=0: yield path
    while pool and len(pool)>=m:
        j=pool.pop()
        yield from allset([u for u in pool if agree33(B[u],B[j])],m-1,path+(j,))
def paths(m):
    for b in R:
        j=B.index(b)
        U=indices(mask1(b),b[0])
        for group in allset(U,m-1,(j,)):yield (),group
    for j in [j for j,b in enumerate(B)if pure(b) and normB(b)==b]:
        U=[u for u,b in enumerate(B)if pure(b)and agree33(B[j],b)]
        for group in allset(U,m-1,(j,)):yield (),group
    for P,M in graphs():
        U=indices(M,[x for x,i in decompose(P)])
        for group in allset(U,m-2*len(P)):yield tuple(P),group
def rest(P,Bs):
    return set(V)-{x for j in Bs for x in B[j][0]}-{x for j in P for x,i in nodes[j]}
def info(P,Bs,Q):
    rem=rest(P,Bs)
    mask=(1<<1152)-1
    for p in Q:mask&=W[pt(p)]
    pool=[L[u]for u in number(mask)if u//32 in rem and set(links(*L[u]))<=rem]
    return rem,pool
def edge4(R,Q):
    U=set.union(*(S[p][1]for p in Q))
    return [e for i,e in enumerate(edges)if i not in U and set(e+cross(e))<=R]
def opts(i):
    # vertical records give a pair of in/out masks
    if i%16>=8:return ((),())
    _,E,B=(one+two)[i%8+(i//16)*8]
    return tuple(tuple(d for d in (2,3,4)if d not in [v for u,v in es])for es in [E,B])
def canon(out):
    return min(tuple(sorted(((x*s+i)%6,(y*s+i)%6)for x,y in out))for s in [1,-1]for i in range(6))
def code(E):
    return sum(1<<(6*x+y)for x,y in E)
def all_cycles():
    for n in range(3,7):
        for p in permutations(range(6),n):
            if min(p)==p[0] and all((p[i]-p[i-1])%6 in (2,3,4)for i in range(n)):
                yield code([(p[i-1],p[i])for i in range(n)])
cycles=sorted(all_cycles())
@lru_cache(None)
def possible(m):
    if m==0:return True
    return any(possible(m^z)for z in cycles if (z&m)==z and z&(m&-m))
stripe=code(canon([(c,(c+d)%6)for c in range(6)for d in (3,4)]))
assert len(cycles)==28 and not possible(stripe)
