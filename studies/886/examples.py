"""Exhaust local axis orders, compare diagonal graphs and rebuild a partial chart."""
from itertools import combinations,permutations,product
from collections import Counter,defaultdict
if not __debug__:raise RuntimeError('Enable assertions')
def permutation(xs):
    return dict(zip(xs,xs[1:]+xs[:1]))
def reverse(p):return {y:x for x,y in p.items()}
def choices(n,m,t):
    p=permutation(tuple(range(n)))
    for subset in combinations(range(n),t):
        v=subset+tuple(range(n,n+m-t))
        for rest in permutations(v[1:]):
            q=permutation((v[0],)+rest)
            if all(p.get(i)!=j and p.get(j)!=i for i,j in q.items()):
                yield p,q
def commute(p,q):
    return [x for x in set(p)&set(q) if p.get(q[x]) is not None and p[q[x]]==q.get(p[x])]
def chord(n,q):
    return any(x<n and y<n and (y-x)%n==3 for x,y in q.items())
types={}
for n in range(3,7):
    for m in range(3,7):
        t=min(n,m)
        A=list(choices(n,m,t))
        if t==5 or n==m:
            assert all(commute(p,q) for p,q in A)
            types[n,m,t]=A
        if n==6 and m>=5:
            assert all(chord(n,q) for p,q in choices(n,m,5))
for n in [5,6]:
    for m in [5,6]:
        A=list(choices(n,m,5))
        if n!=6 or m!=6:assert all(commute(p,q) for p,q in A)
        types[n,m,5]=A
print("axis sizes, intersection, residual oriented orders")
for key,v in sorted(types.items()):print(*key,len(v))
def short(p,q,u,v):
    # Check directly for a short cycle by listing graph neighbours.
    g=defaultdict(set)
    for a,b in [(p,u),(q,v)]:
        for i,j in product(a,b):
            x=(i,j);y=(a[i],b[j])
            g[x].add(y);g[y].add(x)
    for x,y in combinations(g,2):
        if len(g[x]&g[y])>int(y not in g[x]):return True
    return False
tests=0
for a,b in product([5,6],repeat=2):
    for (p,q),(u,v) in product(types[a,a,a],types[b,b,b]):
        assert short(p,q,u,v)
        tests+=1
print("identical support tests",tests)
total=0
for a,b,c,d in product([5,6],repeat=4):
    # Distinct row sets and distinct column sets, five common on each.
    if a==c==5 or b==d==5:continue
    for (p,q),(u,v) in product(types[a,c,5],types[b,d,5]):
        assert short(p,q,u,v)
        total+=1
print("five common rows and five common columns",total)
# Positive control. Two rectangles meet in one cell using distinct axes.
assert not short(permutation((0,1,2,3,4,5)),permutation((0,6,7,8,9,10)),
                 permutation((0,1,2,3)),permutation((0,4,5,6)))
print("one shared cell passes")
# On the 54 active parents of Study 884, recover the full
# six-by-six and six-by-four patterns from the edge data.
def torus():
    d={}
    for i,j in product(range(6),range(9)):
        a=i*9+j
        for p,q,u in [(1,0,0),(0,1,2*i),(1,1,2*i+1)]:
            b=(i+p)%6*9+(j+q)%9
            for z in range(56):
                k=6 if z<48 else 4
                t=z//k*k+(z+u)%k
                d[a,z,b]=t
                d[b,t,a]=z
    return d
d=torus()
assert len(d)==2*162*56
seen=Counter()
for a in range(54):
    nbr=[b for b in range(54) if (a,0,b) in d]
    assert len(nbr)==6
    edges=set()
    for b in nbr:
        for c in nbr:
            if (b,0,c) not in d:continue
            # A column of the base xA is labelled at A itself.
            f=[d[c,d[b,d[a,z,b],c],a] for z in range(56)]
            if f[0]==1:
                edges.add((b,c))
                for z in range(56):
                    k=6 if z<48 else 4
                    assert f[z]==z//k*k+(z+1)%k
            else: assert f[0]==5
    assert len(edges)==6
    step=dict(edges)
    x=nbr[0]; ring=[]
    while x not in ring:
        ring.append(x)
        x=step[x]
    assert len(ring)==6 and x==ring[0]
    for base in list(range(0,48,6))+[48,52]:
        k=6 if base<48 else 4
        for b,z in product(nbr,range(base,base+k)):
            c=step[b]
            assert d[b,d[a,z,b],c]==d[a,base+(z-base+1)%k,c]
        seen[k]+=1
assert seen=={4:108,6:432}
print("54 original bases, 4 by 6 and 6 by 6",seen[4],seen[6])
# In this partial example the designated cycles partition the 56 columns.
assert 108*24+432*36==54*6*56
print("occupied cells in those rectangles",108*24+432*36)
# Both marked rectangles. The first is 3 by 5, the other
# is either 3 by 5 or 5 by 3. Both supports must differ.
for n,m in [(3,3),(5,5),(3,5),(5,3)]:
    largest=max(t for t in range(1,min(n,m)+1) if not n==m==t and
                any(choices(n,m,t)))
    assert largest=={(3,3):1,(5,5):4,(3,5):2,(5,3):2}[n,m]
    print("axis",n,m,"maximum intersection",largest)
