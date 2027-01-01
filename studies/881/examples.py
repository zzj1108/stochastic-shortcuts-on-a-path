"""Independent local checks. No degree-57 completion is assumed."""
from itertools import product,combinations
from collections import Counter,defaultdict
if not __debug__:raise RuntimeError('Enable assertions')
def link(g,x,y):
    assert x!=y
    g[x].add(y);g[y].add(x)
def girth(g):
    return all(len(g[x]&g[y])<=int(y not in g[x]) for x,y in combinations(g,2))
def meet(g,x,y):
    assert x!=y and y not in g[x]
    if g[x]&g[y]:
        u,=g[x]&g[y]
        return u
    u=len(g)
    link(g,x,u);link(g,y,u)
    return u
def core(i):return i%6
def tip(i):return 6+i%3
def b(i):return 9+i%3
def p(i):return 12+i%6
def chart(m):
    g=defaultdict(set)
    for i in range(6):
        link(g,i,core(i+1));link(g,i,tip(i))
        link(g,i,p(i));link(g,b(i),p(i))
        if m[i]:link(g,p(i),p(i+2))
    for i,j in product(range(3),repeat=2):
        if i!=j:link(g,tip(i),b(j))
    return g
def track(g,base,cs,period):
    assert len(set(cs))==len(cs) and set(cs).isdisjoint(base)
    assert all(g[v]&set(base)=={base[i%len(base)]}for i,v in enumerate(cs))
    assert all(y in g[x]for x,y in zip(cs,cs[1:]))
    assert (cs[-1] in g[cs[0]])==period
def flags(g):
    t={(i,(i+j)%6):meet(g,p(i),core(i+j)) for i in range(6)for j in (2,-2)}
    # For each pentagon, the two middle children of the putative ten-cycle.
    return [(t[(i+1)%6,(i+3)%6],t[(i+2)%6,i])for i in range(6)]
def windows(g,i,c,f):
    # Read out the claw and pentagon paths from their branch labels.
    a=[core(i),core(i+2),tip(i+1)]
    ch=[tip(i),core(i+3),core(i+4),core(i+5),tip(i+2),b(i),
        p(i),p(i+2),b(i+2)]
    track(g,a[1:]+a[:1],ch[7:]+ch[:7],bool(c))
    # H has the four core points i..i+3 and tip i. The outside
    # path starts at tip i+2. Its fifth branch in star order is tip i.
    labs=[core(i+2),core(i),core(i+3),core(i+1),tip(i)]
    left,right=f
    outside=[tip(i+2),core(i+5),core(i+4),tip(i+1),b(i+2),
             p(i+2),right,left,p(i+1),b(i+1)]
    track(g,labs[2:]+labs[:2],outside[7:]+outside[:7],left in g[right])
def check():
    counts=Counter();total=0;survive=Counter()
    for m in product(range(2),repeat=6):
        g=chart(m)
        if not girth(g):continue
        counts[sum(m)]+=1
        f=flags(g);assert girth(g)
        for i in range(6):windows(g,i,m[i],f[i])
        for mask in product(range(2),repeat=6):
            # Try adding the six closures to these specific partial graphs.
            # No search for additional identifications is used here.
            h={i:set(s)for i,s in g.items()}
            for k,(u,v)in enumerate(f):
                if mask[k]:link(h,u,v)
            total+=1
            if not girth(h):continue
            t=[int(u in h[v])for u,v in f]
            for i in range(6):
                windows(h,i,m[i],f[i])
                if m[i] and m[(i+1)%6]:
                    assert not t[i]
                    assert not (t[i-1] and t[(i+1)%6])
                    if m[(i+2)%6]:assert not (t[i-1] and t[(i+2)%6])
            survive[sum(m),sum(t)]+=1
    assert sum(counts.values())==49
    print('charts by chord count',sorted(counts.items()))
    print('closure subsets tried on fixed charts',total,'passing girth',sum(survive.values()))
    print('maximum number of closed ten-step paths by chord count',
          [max(y for x,y in survive if x==i)for i in range(5)])
def petersen():
    pts=list(map(set,combinations(range(5),2)))
    g=[{j for j,y in enumerate(pts)if not x&y}for x in pts]
    rings=[]
    for s in combinations(range(10),5):
        if all(len(set(s)&g[x])==2 for x in s):rings.append(s)
    assert len(rings)==12
    for s in rings:
        c=set(s)
        t=[s[0]]
        for i in range(4):t.append(min(c-g[t[-1]]-set(t)))
        outer=[next(iter(g[x]-c))for x in t]
        assert all(outer[(i+1)%5]in g[outer[i]] for i in range(5))
    print('pentagons and complementary star cycles in Petersen',len(rings))
check()
petersen()
