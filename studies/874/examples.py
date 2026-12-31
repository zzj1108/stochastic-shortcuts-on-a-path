"""Checks independent of the reduced Lean search. Use Python with assertions."""
from itertools import combinations,permutations
from collections import Counter,defaultdict
if not __debug__:raise ValueError('Enable assertions')
def support(k):
    # Seed one tile on three rows and k columns. Follow actual flips
    # for which the two tips already have a common neighbour.
    G=defaultdict(set)
    def add(u,v):
        G[u].add(v);G[v].add(u)
    def p(i,j):return 5+i*k+j%k
    for i in range(4):
        add(0,1+i)
        for j in range(k):
            add(1+i,p(i,j))
            if i:
                add(p(0,j),p(i,j))
                add(p(i,j),p(i%3+1,j+1))
    for u,v in combinations(G,2):
        assert len(G[u]&G[v])<=(0 if v in G[u]else 1)
    seed=frozenset([0,1,2,3,p(0,0),p(1,0),p(2,1),p(0,1),p(1,1)])
    seen={seed}
    stack=[seed]
    holes=defaultdict(set)
    while stack:
        Q=stack.pop()
        tips={z for z in Q if len(G[z]&Q)==2}
        assert len(tips)==3 and all(len(G[z]&Q)==3 for z in Q-tips)
        for r in tips:
            u,v=tips-{r}
            if G[u]&G[v]:
                z,=G[u]&G[v]
                assert z not in Q and z not in G[r]
                nxt=Q-{r}|{z}
                if nxt not in seen:
                    stack.append(nxt);seen.add(nxt)
            else:
                holes[frozenset((u,v))].add(r)
    print('shell',k,'points',len(G),'states',len(seen),'missing meetings',len(holes))
    if k==4:
        far={frozenset((u,v))for u,v in combinations(G,2)if v not in G[u] and not G[u]&G[v]}
        assert len(seen)==72 and len(far)==24 and set(holes)==far
        assert all(z=={0}for z in holes.values())
        assert not any(all(frozenset(pair)in far for pair in combinations(t,2))for t in combinations(G,3))
        for a in range(1,5):
            avoid=[h for h in far if not G[a]&h]
            assert len(avoid)==12 and set(Counter(x for h in avoid for x in h).values())=={2}
            # Traverse the avoidance cycle and compare every opposite pair.
            order=[min(avoid,key=lambda h:sorted(h))]
            while len(order)<12:
                opts=[h for h in avoid if h not in order and h&order[-1]]
                assert len(opts)==(2 if len(order)==1 else 1)
                order.append(min(opts,key=lambda h:sorted(h)))
            assert order[0]&order[-1]
            for j,h in enumerate(order):
                assert order[(j+6)%12]==frozenset(5+4*((v-5)//4)+(v-5+2)%4 for v in h)
        for a,b in combinations(range(1,5),2):
            shared=[h for h in far if not (G[a]|G[b])&h]
            assert len(shared)==4
        print("4 avoidance cycles of length 12, 48 antipodes, 6 shared tests")
    elif k==5:
        u=[p(1+j%3,2*j)for j in range(15)]
        assert len(set(u))==15
        for j,x in enumerate(u):
            y=u[(j+1)%15]
            assert x in G[u[(j+2)%15]] and frozenset([x,y]) in holes
        print("15 distinct required pairs with all 15 distance-two chords")
    else:
        for i in (1,2,3):
            for j in range(k):
                assert frozenset((p(i,j),p(1+i%3,j+2))) in holes
        print("18 distinct required pairs")

def degreeSeven():
    G=[set() for _ in range(50)]
    def edge(i,j):
        G[i].add(j); G[j].add(i)
    for i in range(5):
        for a in range(5):
            edge(5*i+a,5*i+(a+1)%5)
            edge(25+5*i+a,25+5*i+(a+2)%5)
            for j in range(5):edge(i*5+a,25+5*j+(i*j+a)%5)
    def meet(u,v):
        z,=G[u]&G[v]
        return z
    for u,v in combinations(range(50),2):
        assert len(G[u])==len(G[v])==7
        assert len(G[u]&G[v])==(0 if v in G[u]else 1)
    visits=Counter()
    for x in range(50):
        for A,B in combinations(G[x],2):
            for a in G[A]-{x}:
                b=meet(a,B)
                H=frozenset((x,A,B,a,b))
                assert len(H)==5
                for C in G[x]-H:
                    c=meet(C,b)
                    u=meet(c,A)
                    v=meet(u,B)
                    t=meet(v,a)
                    D=meet(t,x)
                    assert D==C and not H&{c,u,v,t,C} and len({c,u,v,t,C})==5
                    visits[H]+=1
    assert len(visits)==1260 and set(visits.values())=={25}
    print("degree seven: pentagons",len(visits),"fixed corner labels",sum(visits.values()))

def orbit(n):
    # Pentagon positions in star order, matched by increasing step.
    H=range(5)
    G=defaultdict(set)
    def add(a,b):
        G[a].add(b);G[b].add(a)
    def at(i):return 5+i%(5*n)
    for i in H:add(i,(i+2)%5)
    for j in range(5*n):
        add(at(j),j%5);add(at(j),at(j+1))
    for a,b in combinations(G,2):assert len(G[a]&G[b])<=int(a not in G[b])
    def mu(a,b):
        t,=G[a]&G[b];return t
    for j in range(5*n):
        for sign in (1,-1):
            x,b,A,B,a=[(j+sign*i)%5 for i in H]
            C=at(j);c=mu(C,b);u=mu(c,A);v=mu(u,B);t=mu(v,a);D=mu(t,x)
            assert D==at(j+5*sign)
            assert [mu(C,b),mu(c,A),mu(u,B)]==[c,u,v]
            assert [mu(D,v),mu(t,A),mu(a,B)]==[t,a,b]
    print("partial star orbit",n,"oriented corner tests",10*n)
if __name__=="__main__":
    degreeSeven()
    for k in (4,5,6):support(k)
    for n in (2,3,4):orbit(n)
