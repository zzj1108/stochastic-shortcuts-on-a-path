"""Generate the packet census and the finite inputs to P889.lean."""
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
def paths():
    # Without a double, any non-pure packet may serve as root.
    hist=Counter()
    for b in R:
        U=indices(mask1(b),b[0])
        counts=Counter(len(c)+1 for c in allset(U,0))
        assert max(counts)<=6
        hist[max(counts)]+=1
    print('non-pure roots by maximum size',sorted(hist.items()))
    for j in [j for j,b in enumerate(B)if pure(b) and normB(b)==b]:
        U=[u for u,b in enumerate(B)if pure(b)and agree33(B[j],b)]
        for group in allset(U,7,(j,)):yield (),group
    for P,M in graphs():
        U=indices(M,[x for x,i in decompose(P)])
        for group in allset(U,8-2*len(P)):yield tuple(P),group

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
def broken(P,Bs,Q,A):
 D=defaultdict(set)
 for x,i in Q+A:D[x].add(i)
 for flip in [0,1]:
    n=0
    for i in range(6):
        coords=[i*6+j if not flip else j*6+i for j in range(6)]
        if all(D[x] and set(k^(8 if flip else 0)for k in D[x])=={19}for x in coords)or all(D[x] and set(k^(8 if flip else 0)for k in D[x])=={20}for x in coords):n+=1
    yield n
def candidates(s,A):
    aa=[p for p in A if p[0] in s and set(links(*p))<=s]
    tags=lambda U:len({x//6 for x in U})*len({x%6 for x in U})
    for t in range(2,5):
        for ps in combinations(aa,t):
            if not all(relaxed(p,q)for p,q in combinations(ps,2)):continue
            v=s-{p[0]for p in ps}
            if t==4 and tags(s)==4:yield ps
            if t==2 and {dest(*p)for p in ps if p[1]<16}==v:yield ps
            if t==3:
                y,=v
                for a in ps:
                    if a[1]>=16 or dest(*a)!=y:continue
                    sub=s-{a[0]}
                    if all(p[1]<16 and dest(*p)==y for p in ps) or (tags(sub)==3 and all(set(links(*b))<=sub for b in ps if b!=a)):yield ps;break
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
def witness(Q):
    D=dict(Q)
    for flip,r in product(range(2),range(6)):
        sites=[r*6+c if flip==0 else c*6+r for c in range(6)]
        if any(x not in D or not axisV(D[x]^(8*flip))for x in sites):continue
        rec=[opts(D[x]^(8*flip))for x in sites]
        out={(c,(c+d)%6)for c in range(6)for d in rec[c][0]}
        rev={((c+d)%6,c)for c in range(6)for d in rec[c][1]}
        assert out==rev
        m=code(canon(out))
        if not possible(m):return m
    raise ValueError("unresolved tiling")
def family(rem,pool,Q):
    # The four-site packets have two, three or four labelled sources.
    usable={x for x,i in pool}|{dest(x,i)for x,i in pool if i<16}
    D=[(s,p)for g in combinations(sorted(usable),4)for s in [frozenset(g)]for p in candidates(s,pool)]
    nodes4=[]
    for j,(s,p) in enumerate(D):
        allow=sum(1<<k for k,(r,q) in enumerate(D)
            if r.isdisjoint(s) and all(relaxed(a,b)for a in p for b in q))
        nodes4.append((1<<j,cells(s),allow))
    def exact(left,mask,chosen):
        if not left:yield chosen;return
        for j in number(mask):
            bit,m,a=nodes4[j]
            if m&(left&-left):
                assert (m&left)==m
                yield from exact(left^m,mask&a,chosen|bit)
    tilings=list(exact(cells(rem),(1<<len(D))-1,0))
    failed=[]
    for v in tilings:
        z=Q+[p for j in number(v)for p in D[j][1]]
        failed.append((v,witness(z)))
    return cells(rem),nodes4,failed
def census():
    four()
    print('fixed edges, optional edges, conflicts',len(core),len(edges),sum(map(len,conf))//2)
    print('double records and roots',len(nodes),len(roots))
    print('packets by records and single arrows',sorted(Counter(map(classB,B)).items()))
    print('cycle count, uniform mask',len(cycles),stripe)
    print('double cliques by size',sorted(Counter(len(P)for P,M in graphs()).items()))
    hist=Counter();before=Counter();sizes=Counter()
    cases=[];nums=[];badlines=Counter()
    for P,Bs in paths():
        k=len(P);w=2*k+len(Bs)-8
        before[k,w]+=1
        Q=decompose(P)+[p for j in Bs for p in B[j][1]]
        if not valid(union(Q)):continue
        rem,pool=info(P,Bs,Q)
        assert len(rem)==36-2*k-3*len(Bs)
        E=edge4(rem,Q)
        dark=rem-{x for x,i in pool}-{y for p in pool for y in links(*p)}-{x for a in E for x in a+cross(a)}
        if len(dark)>w:
            hist[k,w,'dark']+=1;nums.append((k,len(Bs),len(dark),0));continue
        h=max(broken(P,Bs,Q,pool))
        if not E and all(i>=16 for x,i in pool) and h>w:
            assert k==0 and all(pure(B[j])for j in Bs)
            hist[k,w,'stripe']+=1;nums.append((k,len(Bs),0,h));continue
        assert w==0
        data=family(rem,pool,Q)
        m,ns,fail=data
        sizes[len(rem),len(ns),len(fail)]+=1
        hist[k,w,'cycle' if fail else 'tiling']+=1
        for _,z in fail:badlines[z]+=1
        cases.append((k,len(Bs),data))
    print('before joint short-cycle tests',sorted(before.items()))
    print('by k, excess and exclusion',sorted(hist.items()))
    print('outcomes',sorted(Counter({s:sum(n for (k,w,t),n in hist.items() if t==s)for s in ('dark','stripe','tiling','cycle')}).items()))
    print('tiling inputs by sites, nodes and covers',sorted(sizes.items()))
    print('final cycle masks',sorted(badlines.items()))
    return sorted(set(nums)),cases,sorted(set(badlines)|{stripe})
def tables(nums,cases,bad):
    def prod(L):return '⟨'+', '.join(map(str,L))+'⟩'
    def arr(L):return '['+', '.join(prod(a) for a in L)+']'
    out=['def cycles : List Nat := '+str(cycles),'def forbidden : List Nat := '+str(bad),
        'def bins : List Bin := '+arr(nums)]
    for j,(k,t,(m,ns,fail)) in enumerate(cases):
        out.append('def cv'+str(j)+' : Board := '+prod([k,t,m,(1<<len(ns))-1,arr(ns),arr(fail)]))
    out.append('def boards : List Board := ['+', '.join('cv'+str(j)for j in range(len(cases)))+']')
    return '\n'.join(out)+'\n'
if __name__=='__main__':
    D=tables(*census())
    assert D in Path('P889.lean').read_text()
    print('Lean tables regenerated')
