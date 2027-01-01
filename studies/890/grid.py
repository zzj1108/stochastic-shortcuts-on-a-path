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

# The following portion uses offsets on either axis.
def links(x,i):
    if i<16:return [dest(x,i)]
    r=two[i%8][1][0][0]
    return [shift(x,t,0) if i<24 else shift(x,0,t) for t in [2,3,4] if t!=r]
def axisV(i):return i%16<8
def row(x,i):return x//6 if axisV(i) else x%6
def col(x,i):return x%6 if axisV(i) else x//6
def rowmates(x,i,y):return row(x,i)==row(y,i)
def needs(x,i,y,j,small=True):
    if y in links(x,i):
        if x not in links(y,j):return False
        if small and len(set([x,y]+links(x,i)+links(y,j)))>3:return False
    if rowmates(x,i,y) and axisV(i)!=axisV(j):
        for es in (one+two)[i%8+(i//16)*8][1:]:
            d=(col(y,i)-col(x,i))%6
            if d in [2,3,4] and d not in [v for u,v in es]:return False
    return True
def comp(p,q):return ok(p,q) and p[0]!=q[0] and needs(*p,*q) and needs(*q,*p)

def relaxed(p,q):
    return ok(p,q) and p[0]!=q[0] and needs(*p,*q,False) and needs(*q,*p,False)
def union(states):return {edges[t] for p in states for t in S[p][0]}
def incoming(x):
    for a,b in [(2,0),(4,0),(0,2),(0,4),(3,0),(0,3)]:
        y=shift(x,a,b)
        for i in range(16):
            if dest(y,i)==x:yield (y,i)
def corner(x,e):
    # added chord e, one internal row and col consumed
    T=edges.index(e)
    U,W=blocks(x)
    assert T in U|W
    a,b,c,d=axis(e)
    r=a+b-x//6;s=c+d-x%6
    def avoids(i):
        a,b,c,d=axis(edges[i])
        return r not in [a,b] and s not in [c,d]
    # opposite reading has extra using internal row to exterior and external to internal leaving 2 slots. same uses i↔j, +1 or2
    if T in W:U,W=W,U
    for n in [1,2]:
        for m,k in product(combinations([i for i in U if avoids(i)],n),combinations([i for i in W if avoids(i)],2)):
            D=set(m+k+(T,))
            if not fresh(D):continue
            yield D,inc[x]-D|set().union(*(conf[j] for j in D))
def match(DATA,frozenset0=set(),ban=set()):
    if not DATA:
        yield frozenset0
        return
    for u,v in DATA[0]:
        if ban&u or frozenset0&v:continue
        yield from match(DATA[1:],frozenset0|u,ban|v)

def four():
    sizes=[]
    for e in edges:
        if 0 not in e: continue
        sets=[list(corner(x,e)) for x in e+cross(e)]
        options=list(match(sets))
        sizes.append((e[-1],list(map(len,sets)),len(options)))
        assert not any(valid({edges[i]for i in q}) for q in options)
    print('mixed four, other endpoint and corner counts, joint candidates',sizes)
