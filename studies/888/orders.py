"""Generate the local data from the 6 by 6 diagonal grid. No external packages."""
from itertools import product, combinations
from collections import Counter
from pathlib import Path
if not __debug__:raise RuntimeError("Enable assertions")
V=range(36)
def shift(x,i,j):
    r,c=divmod(x,6)
    return ((r+i)%6)*6+(c+j)%6
def edge(a,b):return tuple(sorted((a,b)))
core={edge(x,shift(x,1,1)) for x in V}
def axis(e):
    x,y=e
    return (x//6,y//6,x%6,y%6)
def cross(e):
    i,j,u,v=axis(e)
    return edge(6*i+v,6*j+u)
def valid(es):
    # Short cycles, matching injectivity and the reverse two-cycle.
    if any(cross(e) in es for e in es):return False
    N=[set() for x in V]
    for x,y in core|es:N[x].add(y);N[y].add(x)
    for x,row in enumerate(N):
        if any(y//6==x//6 or y%6==x%6 for y in row):return False
        for y,z in combinations(row,2):
            if y//6==z//6 or y%6==z%6 or y in N[z] or len(N[y]&N[z])>1:return False
    return True
edges=[e for e in combinations(V,2) if e not in core and valid({e})]
assert len(edges)==108
inc=[set() for _ in V]
for i,e in enumerate(edges):
    for v in e+cross(e):inc[v].add(i)
conf=[set() for _ in edges]
for i,j in combinations(range(len(edges)),2):
    if not valid({edges[i],edges[j]}):
        conf[i].add(j);conf[j].add(i)
def fresh(s):return all(not(conf[i]&s) for i in s)
def blocks(x):
    return {i for i in inc[x] if x in edges[i]}, {i for i in inc[x] if x not in edges[i]}
def ids(t):
    a,b,c,d=axis(edges[t])
    return a+b,c+d
def local(n):
    # At O the nz row coordinates are the two remaining internal rows
    # for n=2, or the one remaining internal row for n=1.
    U,W=blocks(0)
    out=[]
    for a,b in product(combinations(U,n),combinations(W,n)):
        if not fresh(set(a+b)):continue
        row=lambda l:{ids(t)[0] for t in l}
        col=lambda l:{ids(t)[1] for t in l}
        if row(a)!=row(b) or col(a)==col(b):continue
        assert len(row(a))==len(col(a))==len(col(b))==n
        h=(9-sum(row(a))) if n==2 else 0
        out.append((h,tuple(sorted(map(ids,a))),tuple(sorted(map(ids,b)))))
    return sorted(out)
one,two=local(2),local(1)
assert len(one)==len(two)==8
def point(x,i):
    h,a,b=(one+two)[i%8+8*(i//16)]
    flip=(i%16)>=8
    def to(u,v):return shift(x,v,u) if flip else shift(x,u,v)
    s={edges.index(edge(x,to(u,v))) for u,v in a}
    s.update(edges.index(edge(to(u,0),to(0,v))) for u,v in b)
    assert fresh(s)
    return s,inc[x]-s|set().union(*(conf[j] for j in s))
S={(x,i):point(x,i) for x in V for i in range(32)}
def ok(u,v):
    if u[0]==v[0]:return u==v
    return not (S[u][0]&S[v][1] or S[v][0]&S[u][1])
def dest(x,i):
    h=one[i%8][0]
    return shift(x,0,h) if i>=8 else shift(x,h,0)
nodes=[]
for x,i in product(V,range(16)):
    y=dest(x,i)
    if y<=x:continue
    for j in range(16):
        if dest(y,j)==x and ok((x,i),(y,j)):nodes.append(((x,i),(y,j)))
assert len(nodes)==720
def agree(a,b):
    return set(u[0] for u in a).isdisjoint(u[0] for u in b) and all(ok(u,v) for u in a for v in b)
adj=[set() for t in nodes]
for i,j in combinations(range(len(nodes)),2):
    if agree(nodes[i],nodes[j]):adj[i].add(j);adj[j].add(i)
# Each receiver has 32 local options and six groups of incoming options.
# Each of the four distance-2 directions gives 2, each antipode gives 4.
def lanes(x):
    a=[(x,i) for i in range(32)]
    for d in [(2,0),(4,0),(0,2),(0,4),(3,0),(0,3)]:
        z=shift(x,*d)
        a.extend((z,i) for i in range(16) if dest(z,i)==x)
    assert len(a)==48
    return a
coords=[s for x in V for s in lanes(x)]
def mask(t):
    return sum(1<<i for i,s in enumerate(coords) if all(ok(s,u) for u in t))
roots=[i for i,((x,k),(y,l)) in enumerate(nodes) if x==0 and k<8 and y in (12,18)]
assert len(roots)==18
def common(T):
    poss={s for s in S if all(ok(s,u) for t in T for u in nodes[t])}
    covered={x for x,i in poss}
    sources=[set() for x in V]
    for x,i in poss:
        if i<16:sources[dest(x,i)].add(x)
    return sum(x not in covered and len(sources[x])<2 for x in V)
def cliques(T,pool):
    yield T
    while pool:
        u=pool.pop()
        yield from cliques(T+[u],pool&adj[u])
def allcliques():
    # No symmetry quotient in this cross-check.
    counts=Counter();minimum={}
    for T in cliques([],set(range(len(nodes)))):
        k=len(T);counts[k]+=1
        if k>=3:
            b=common(T)
            minimum[k]=min(minimum.get(k,36),b)
            assert b>=4*k-7
    print('all cliques by size',sorted(counts.items()))
    print('minimum blocked cells',sorted(minimum.items()))
def leanData():
    out=[]
    for t,i in enumerate(roots):
        ys=sorted(adj[i])
        out.append(f'def root{t} : Root := ⟨{mask(nodes[i])}, [')
        lines=[]
        for j,y in enumerate(ys):
            nexts=sum(1<<k for k,z in enumerate(ys) if k>j and z in adj[y])
            lines.append(f'  ⟨{1<<j}, {nexts}, {mask(nodes[y])}⟩')
        out.append(',\n'.join(lines)+']⟩')
        out.append(f'theorem verified{t} : audit root{t} = true := by decide')
    return '\n'.join(out)+'\n'
if __name__=='__main__':
    print('core edges, possible extras, forbidden pairs',len(core),len(edges),sum(map(len,conf))//2)
    print('one internal neighbour consumed',one)
    print('two internal neighbours consumed',two)
    print('clean doubles and compatible pairs',len(nodes),sum(map(len,adj))//2)
    print('root neighbourhood sizes',[len(adj[i]) for i in roots])
    data=leanData()
    if Path('P888.lean').exists():assert data in Path('P888.lean').read_text()
    print('Lean data regenerated')
    allcliques()
