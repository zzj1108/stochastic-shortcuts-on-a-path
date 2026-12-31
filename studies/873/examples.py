"""Checks independent of the reduced Lean search. Use Python with assertions."""
from itertools import combinations,permutations
from collections import Counter,defaultdict
if not __debug__:raise ValueError('Enable assertions')
def cyc(n):
 yield ()
 for d in range(3,n+1):
  for S in combinations(range(n),d):
   for p in permutations(S[1:]):
    z=(S[0],)+p
    yield tuple(zip(z,z[1:]+z[:1]))
def grid(m,n):
 # row pairs in order, also prune against girth and column balance
 col=list(cyc(n))
 def add(E,G):
  for x,y in E:
   if any(z//n==y//n or z%n==y%n for z in G[x]) or any(z//n==x//n or z%n==x%n for z in G[y]): return False
   if G[x]&G[y] or any(G[z]&G[y]for z in G[x]):return False
   G[x].add(y);G[y].add(x)
  return True
 def check(i,G):
  for p in range(n):
   for q in range(p):
    if sum(z%n==q for z in G[i*n+p])!=sum(z%n==p for z in G[i*n+q]):return False
  return True
 def go(a,G,D):
  if a==len(rr):
   if all(check(i,G)for i in range(m)) and all(any(G[i*n:(i+1)*n])for i in range(m)) and all(any(G[i*n+j]for i in range(m)) for j in range(n)):
    yield G,D
   return
  i,j=rr[a]
  for c in col:
   C=[x.copy() for x in G]
   if add([(i*n+k,j*n+l)for k,l in c],C):
    if j==m-1 and (not check(i,C) or not any(C[i*n:(i+1)*n])):continue
    yield from go(a+1,C,D+[c])
 rr=list(combinations(range(m),2))
 yield from go(0,[set()for _ in range(m*n)],[])
def blocked(G,m,n):
    # A necessary test for a third row under an exhausted row budget.
    # Allow unspecified edges as long as no same-column collision or
    # triangle already excludes the proposed meeting point.
    for i,j in permutations(range(m),2):
        f={a:y%n for a in range(n)for y in G[i*n+a]if y//n==j}
        for a,b in f.items():
            p=i*n+a
            q=j*n+f[b]
            def target(k):
                for u,v in [(p,q),(q,p)]:
                    for z in G[u]:
                        if z//n==k:
                            return z%n!=v%n and not G[z]&G[v]
                return True
            if not any(target(k)for k in set(range(m))-{i,j}):return True
    return False

def small():
    for m,n,total,ok in [(3,3,0,0),(3,4,6,6),(4,3,6,0),(4,4,72,0),(3,5,24,24),(4,5,72,0)]:
        T=Counter()
        for G,D in grid(m,n):
            w=sum(map(len,D))
            odds=sum(len(v)%2 for v in G)
            assert 10*w>=120+9*odds
            T[w,not blocked(G,m,n)]+=1
        print('rows columns tables unblocked',m,n,sum(T.values()),sum(t for (w,b),t in T.items() if b),sorted(T.items()),flush=True)
        assert sum(T.values())==total and sum(t for (w,b),t in T.items() if b)==ok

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
    else:
        forced=[frozenset([p(i,j),p((i+1)%3+1,j+1)])for i in (1,2,3)for j in range(5)]
        assert len(set(forced))==15 and all(z in holes for z in forced)
        for z in forced:
            allowed=[]
            for j in range(5):
                c=p(0,j)
                if not any(G[v]&G[c] or v in G[c] for v in z):allowed.append(j)
            assert len(allowed)==1
        print('five-column distinct target pairs',len(forced))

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
    copies=Counter()
    for x,y in combinations(range(50),2):
        if x not in G[y]:continue
        R=G[x]-{y};C=G[y]-{x}
        cell={meet(a,b):(a,b) for a in R for b in C}
        assert len(cell)==36
        seen=Counter();inc=Counter()
        for u,v in combinations(cell,2):
            if v not in G[u]:continue
            a,b=cell[u];c,d=cell[v]
            q=meet(a,d);r=meet(c,b)
            assert q in G[r]
            S=frozenset([x,y,a,b,c,d,u,v,q,r])
            assert len(S)==10 and all(len(G[i]&S)==3 for i in S)
            seen[S]+=1;inc[u]+=1;inc[v]+=1
        assert len(seen)==45 and set(seen.values())=={2}
        assert len(inc)==36 and set(inc.values())=={5}
        copies.update(seen.keys())
    assert len(copies)==525 and set(copies.values())=={15}
    print('degree seven: 175 edges, 45 copies at each, 525 distinct copies')
if __name__=='__main__':
    degreeSeven();support(4);support(5);small()
