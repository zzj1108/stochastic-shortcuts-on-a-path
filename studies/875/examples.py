"""Finite grid checks. All vertices belong to partial graphs only."""
from itertools import permutations,combinations,product
from collections import defaultdict,Counter
if not __debug__:raise RuntimeError("Enable assertions")

def audit(name,arcs):
    D=set(arcs)
    D.update((j,i,b,a) for i,j,a,b in list(D))
    assert len(D)==2*len(arcs)
    x,y='x','y'
    G=defaultdict(set)
    def add(u,v):
        G[u].add(v); G[v].add(u)
    add(x,y)
    rows={i for i,j,a,b in D}
    cols={a for i,j,a,b in D}
    for i,j,a,b in D:
        assert i!=j and a!=b
        add(x,('r',i));add(y,('c',a))
        add(('r',i),(i,a));add(('c',a),(i,a))
        add((i,a),(j,b))
    for u,v in combinations(G,2):
        assert len(G[u]&G[v])<=int(u not in G[v])
    def mu(u,v):
        z,=G[u]&G[v];return z
    P={(i,j,a):d for d in D for i,j,a,b in [d]}
    Q={(a,b,i):d for d in D for i,j,a,b in [d]}
    assert len(P)==len(Q)==len(D)
    def R(d):i,j,a,b=d;return P[i,j,b]
    def S(d):i,j,a,b=d;return Q[a,b,j]
    def I(d):i,j,a,b=d;return (j,i,b,a)
    def T(d):return R(S(I(d)))
    def trans(d):
        i,j,a,b=d
        # Star order x, cell, y, row parent, column parent.
        t=('r',j)
        for v in ((i,a),y,('r',i),('c',a),x):t=mu(t,v)
        return t[1]
    def orbit(d):
        s=set()
        while d not in s:s.add(d);d=T(d)
        return frozenset(s)
    def U(d):return I(R(I(d)))
    def V(d):return I(S(I(d)))
    for d in D:
        assert T(d)[1]==trans(d)
        assert R(U(d))==S(V(d))==d
        assert U(V(d))==V(U(d)) if T(T(d))==d else U(V(d))!=V(U(d))
        assert T(S(I(d)))==R(d)
    O={orbit(d)for d in D}
    assert sum(map(len,O))==len(D)
    adj={o:{orbit(f(I(d)))for d in o for f in (S,R)} for o in O}
    assert all(o in adj[q]for o in O for q in adj[o])
    dist={o:0 for o in O if len(o)==2}
    todo=list(dist)
    for o in todo:
        for q in adj[o]:
            if q not in dist:dist[q]=1+dist[o];todo.append(q)
    far=Counter(dist.get(o,99)for o in O if len(o)>=3)
    if len(arcs)<30:assert all(t<=3 for t in far)
    if name=='alternating':
        assert len(G)==32 and len(O)==20 and far=={99:20}
    print(name,'w',len(arcs),'host vertices',len(G),'orbits',sorted(Counter(map(len,O)).items()),'steps to pair',sorted(far.items()))

def build(ws):
    return [(i,j,a,b) for i,j,c in ws for a,b in zip(c,c[1:]+c[:1])]
if __name__=='__main__':
    audit('mixed20',build([(0,1,[0,1,2]),(0,2,[1,0,3]),(0,3,[0,2,1,3]),(1,2,[0,1,2,3]),(1,3,[0,3,2]),(2,3,[1,2,3])]))
    for m,n in [(3,4),(3,5),(3,6),(4,5),(3,7)]:
        audit('cyclic',[(i,(i+1)%m,j,(j+1)%n)for i in range(m)for j in range(n)])
    for w in [22,23]:
        edges=[(0,1,[0,1,2]),(0,2,[0,3,4,1]),(0,3,[0,2,1,4,3]),(1,4,[0,1,2])]
        edges+=([(2,3,[0,3,4,1]),(3,4,[0,2,1])] if w==22 else [(2,3,[0,3,4,1,2]),(2,4,[0,2,1])])
        audit('mixed'+str(w),build(edges))
    alt=[]
    for p in permutations(range(5)):
        i,j,a,b,c=p
        if i<j and sum(u>v for u,v in combinations(p,2))%2==0:alt.append((i,j,a,b))
    audit('alternating',alt)
    # An odd tuple requires one of the two swapped-cell edges
    # whenever the first row is exhausted by the central table.
    pairs=list(combinations(range(5),2))
    def idx(i,a):return pairs.index(tuple(sorted((i,a))))
    def odd(p):return sum(u>v for u,v in combinations(p,2))%2==1
    queries=[p for p in permutations(range(5))if odd(p)]
    pos=set(alt)|{(j,i,b,a)for i,j,a,b in alt}
    for i,j,a,b,c in queries:
        assert all(s in pos for s in [(i,c,a,b),(j,c,b,a),(j,a,b,i),(i,b,a,j)])
        assert (i,j,a,c)in pos and (i,j,c,b)in pos
    def valid(z,k):
        return all(z[idx(i,a)]!=z[idx(j,b)]for i,j,a,b,c in queries if i==k)
    bits=list(product((0,1),repeat=10))
    allowed=[{z for z in bits if valid(z,i)}for i in range(5)]
    assert all(len(s)==2 for s in allowed)
    assert all(not s&t for s,t in combinations(allowed,2))
    print('swap tests: 60 odd tuples, 1024 assignments, two per single star, zero per distinct pair')
