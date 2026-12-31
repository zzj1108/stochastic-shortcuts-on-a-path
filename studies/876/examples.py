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

def odd(t):return sum(i>j for i,j in combinations(t,2))%2
F=range(5)
ev=[p for p in permutations(F) if not odd(p)]
D={(i,j,a,b)for i,j,a,b,c in ev}
audit('alternating',[d for d in D if d[0]<d[1]])
# In the rebased column p(i,a), identify the vertex in each
# mandatory row by the old match, keeping y as -1.
forced=defaultdict(set)
for i,j,a,b,c in permutations(F):
    if not odd((i,j,a,b,c)):continue
    cells={-1:('column',a)}
    for u,v,s,t in D:
        if (u,s)==(i,a):
            assert v not in cells
            cells[v]=(v,t)
    assert len(cells)==4 and set(cells)=={-1,j,b,c}
    assert (i,j,a,c) in D and (i,j,c,b) in D
    q=(j,b)
    possible=[z for z in [a,b,c] if z in cells and cells[z][1]!=q[1]]
    assert possible==[b] and cells[b]==(b,j)
    forced[i].add(tuple(sorted((j,b))))
def neighbors():
    n=defaultdict(set)
    for i,j,a,b in D:n[i,a].add((j,b))
    return n
for i in F:
    assert len(forced[i])==6
    k=0
    for (j,b),(l,c) in combinations(sorted(forced[i]),2):
        if len({j,b,l,c})<4:continue
        n=neighbors()
        for x,y in [(j,b),(l,c)]:
            n[x,y].add((y,x));n[y,x].add((x,y))
        assert any(len(n[x]&n[y])>=2 for x,y in combinations(n,2))
        k+=1
    assert k==3
print('odd tuples',60,'rebased columns',20,'forced swaps per row',6,'disjoint conflicts per row',3)
# Enumerate simple horizontal graphs. Index 0 is a start reached
# at time <=1. Before a low is reached every high has one orbit.
for n in [5,6]:
    edges=list(combinations(range(n),2));counts=Counter()
    for choice in product([0,1],repeat=len(edges)):
        N=[set() for _ in range(n)]
        for (i,j),use in zip(edges,choice):
            if use:N[i].add(j);N[j].add(i)
        if list(map(len,N))!=[3]*4+[2]*(n-4):continue
        lo=set(range(4,n))
        if N[0]&lo:counts[1]+=1
        else:
            assert any(N[j]&lo for j in N[0])
            counts[2]+=1
    assert counts
    print('line',n,'first low at horizontal distance',sorted(counts.items()))
# Sorted line sums and weights of links among non-tight rows.
from itertools import combinations_with_replacement as multi
ok=set()
for S in multi(range(12,24,2),5):
    if sum(S)>70 or S.count(14)>1:continue
    for r in (0,6,8,10):
        if sum(S)+r>70:continue
        m=S.count(12)
        if r:
            assert m>=4
            # Fifth line and extra line each have four tight partners.
            for a,b,t in product(range(5),range(5),[0]+list(range(3,r//2+1))):
                if 3*a+t==S[4] and 3*b+t==r:
                    assert r==6 and S[4]==12
                    ok.add((S,r))
        elif m>=4:
            if S[4]==12:ok.add((S,r))
        elif m==3:
            assert not any(S[3]==S[4]==9+t and 2*t+4<=S[3] for t in range(8))
        else:
            assert m==2 and S[2:]==(14,16,16)
            t=(S[3]+S[4]-S[2]-6)//2
            assert t==6
assert ok=={((12,)*5,r) for r in (0,6)}
print('surviving line sums before transposing',sorted(ok))
assert all(h==4 for h,l in product(range(0,6,2),range(2)) if h+l>=2 and (not h or h+l>=4))
assert 3+4>20//4
print('surviving weights after transposing',[30])
# When one side has seven lines at weight 42, all have size
# four. Count support multisets with all triples of even degree,
# up to reordering the seven lines and fixing the first support.
def supports(m):
    ss=list(combinations(range(m),4))
    faces=[set(combinations(s,3))for s in ss]
    def search(L,deg,P,k):
        if len(L)==7:
            if not P and min(deg)>=4 and all(x%2==0 for x in deg):yield L
            return
        if len(P)>4*(7-len(L)) or any(x+7-len(L)<4 for x in deg):return
        for i in range(k,len(ss)):
            if not L and i:break
            new=[x+(j in ss[i])for j,x in enumerate(deg)]
            if max(new)>6:continue
            yield from search(L+[ss[i]],new,P^faces[i],i)
    yield from search([],[0]*m,set(),0)
def legal_links(L):
    # Each support needs four distinct partners, with different
    # given faces. Solve the simultaneous undirected pairing.
    todo={(i,t)for i,s in enumerate(L)for t in combinations(s,3)}
    def solve(T,E):
        if not T:return True
        i,t=min(T)
        for j in range(i+1,len(L)):
            if (j,t) in T and (i,j) not in E:
                if solve(T-{(i,t),(j,t)},E|{(i,j)}):return True
        return False
    return solve(todo,set())
for m in range(4,8):
    S=list(supports(m))
    assert len(S)==[0,5,0,0][m-4] and not any(map(legal_links,S))
    print('seven lines, symbols',m,'normalized multisets',len(S),'pairable',0)
# Square at weight 42. Try every missing pattern. Tight lines
# on either side are indexed 0..3. Full lines are 4 and 5.
n=good=0
for pairs in product(list(combinations(range(4),2)),repeat=4):
    if any(sum(x in s for s in pairs)!=2 for x in range(4)):continue
    n+=1
    if any(sum(bool(set(p)&set(q)) for q in pairs)!=3 for p in pairs):continue
    good+=1
    required={frozenset(set(range(4))-set(p))for p in pairs}
    assert len(required)==4
    for v in permutations(range(6)):
        if any(v[v[i]]==i for i in range(6)):continue
        assert not required<={frozenset((i,v[i])) for i in range(6)}
assert (n,good)==(90,72)
print('square patterns',n,'enough partners',good,'legal last permutations',0)
