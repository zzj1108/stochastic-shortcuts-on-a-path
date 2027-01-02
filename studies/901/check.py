"""Audit all Lean reports and independently check the numerical boundaries."""
from pathlib import Path
import re
from itertools import product
if not __debug__:raise RuntimeError("Enable assertions")
for filename,report in [("P901.lean","build.log")]:
    src=Path(filename).read_text()
    assert not re.search(r'\b(unsafe|partial_fixpoint|admit|axiom|sorry|native_decide)\b',src)
    names=re.findall(r'^#print axioms (.+)$',src,re.M)
    log=Path(report).read_text().splitlines()
    decl=re.findall(r'^(?:@\[simp\] )?theorem ([\w.]+)',src,re.M)
    assert len(names)==len(set(names))==len(log)==len(decl)
    for a,n,s in zip(decl,names,log):
        assert n.endswith('.'+a) and s.startswith("'"+n+"' ")
        if s.endswith('does not depend on any axioms'):continue
        deps=s.split('depends on axioms: [')[1].removesuffix(']').split(', ')
        assert set(deps)<={'Classical.choice','propext','Quot.sound'}
    print("Lean theorem reports",len(log))
from itertools import combinations
from collections import Counter
from math import comb
from collections import defaultdict

# All set partitions of the nine positions, up to relabelling.
def words(n,p=()):
    if len(p)==n:
        yield p
    else:
        for x in range(max(p,default=-1)+2):
            yield from words(n,p+(x,))
def score(w):
    return sum(x==y for x,y in zip(w,w[1:]+w[:1]))
def charge(n,h,m,M=0,a=0,s=0,p=0,t=0,r=0,u=0,w=0):
    assert 18*h+3*p+16*u+15*w+3*a+4*M<=11*n+4*m+3*s+16*t+6*r
c=Counter()
for z in words(9):
    if any(z[i]==z[(i+4)%9] for i in range(9)):continue
    h=max(Counter(z).values());c[h]+=1
    assert h<=4
    free=[j for j in range(3) if all(z[i]!=z[i-1] for i in range(j,9,3))]
    if h==4:
        assert not free and score(z)>=3
        for k,v in Counter(z).items():
            if v==4:assert any(all(z[(i+j)%9]==k for j in range(4))for i in range(9))
    charge(9,h,score(z),M=9,p=int(h==4),a=3*bool(free))
print('Period 3 legal partitions by maximum',sorted(c.items()))

def rot(L,i):
    i%=len(L)
    return L[i:]+L[:i]
def orbit(L):
    return {tuple(rot(W,i))for W in [L,L[::-1]]for i in range(len(L))}
masks=Counter()
for z in product(range(2),repeat=12):
    if any(sum(z[j::4])==2 for j in range(4)):continue
    h=sum(z);masks[h]+=1
    assert h<=10 or h==12
    if h>=9:assert len([j for j in range(4)if sum(z[j::4])==3])>=3
    m=sum(a*b for a,b in zip(z,rot(z,1)))
    charge(12,h,m,t=int(h==10),r=int(h==9),s=12*int(h==12))
print('Period 4 legal binary masks',sorted(masks.items()))
# Independent graph construction from a set of hits. Merge endpoints
# of hits by components. Isolated children each get a fresh D mate.
def frame(n,I):
    parts=[{i}for i in range(n)]
    for x in I:
        y=(x+4)%n
        a,b=[next(s for s in parts if i in s)for i in (x,y)]
        if a!=b:
            a.update(b);parts.remove(b)
    parts.sort(key=lambda C:(-len(C),min(C)))
    G=defaultdict(set)
    def edge(x,y):
        G[x].add(y);G[y].add(x)
    sets=[set(range(j,n,3))for j in range(3)]+[set(range(n,n+len(parts)))]
    for i in range(n):edge(i,(i+1)%n)
    for j,S in enumerate(parts):
        for i in S:edge(i,n+j)
    for x in G:
        for S in sets:assert len(G[x]&S)<=1
    for x,y in combinations(G,2):
        assert len(G[x]&G[y])<=int(y not in G[x])
    return G,sets

def children(G,sets,skip):
    # Discover paths and cycles in three branches, with no prescribed order.
    todo=set().union(*(S for j,S in enumerate(sets)if j!=skip))
    while todo:
        x=min(todo,key=lambda i:(len(G[i]&todo),i));p=[x]
        todo.remove(x)
        while G[p[-1]]&todo:
            y=min(G[p[-1]]&todo)
            p.append(y);todo.remove(y)
        yield p,p[0] in G[p[-1]]
def inspect(n,I):
    G,S=frame(n,I)
    h=len(I);c=Counter();edges={};claims=set()
    for skip in range(4):
        for p,closed in children(G,S,skip):
            if closed:
                assert len(p)==n
                W=[G[x]&G[y]&S[skip] for x,y in zip(p,rot(p,4))]
                missing=[i for i,v in enumerate(W) if not v]
                assert n-len(missing)==h
                c['closed']+=1
                for i in missing:
                    x,y=p[i],p[(i+4)%n]
                    assert not G[x]&G[y]
                    key=tuple(sorted((x,y)))
                    assert key not in edges
                    edges[key]=skip
            elif len(p)>10:
                W=[G[x]&G[y]&S[skip] for x,y in zip(p,p[4:])]
                if h==9:
                    assert len(p)==13 and not W[0] and not W[-1]
                    # All matches from the original omitted branch to D
                    # are fixed. Neither end comparison uses that branch.
                    assert all(G[z]&S[3]for z in S[skip])
                    assert {p[0],p[-1]}<=S[3]
                    p=p[1:-1];W=W[1:-1]
                else:
                    assert h==10 and len(p)==13, (h,p,W)
                    assert {p[0],p[-1]}<=S[3] and (not W[0])!= (not W[-1])
                    if not W[0]:p=p[1:];W=W[1:]
                    else:p=p[:-1];W=W[:-1]
                    assert (p[0] in S[3])!=(p[-1] in S[3])
                    z=next(x for x in (p[0],p[-1]) if x not in S[3])
                    assert G[z]&S[3] and p[-1] not in G[p[0]]
                assert all(len(V)==1 for V in W) and set.union(*W)==S[skip]
                assert set(range(12))<=set(p)|S[skip]
                # Recover source triples from either direction of reading.
                for q in [p,p[::-1]]:
                    arm=lambda x:next(j for j,T in enumerate(S) if x in T)
                    if h==9:
                        absent={j for j in range(4)if len(set(q)&S[j])==3}
                        assert absent=={3}
                    else:
                        absent={arm(q[0]),arm(q[-1])}
                        assert len(absent)==2 and 3 in absent
                    assert all(len((set(q)|S[skip])&S[j])==4 for j in range(3))
                claims.add(skip);c['run']+=1
    if h==9:assert c=={'closed':1,'run':3}and len(claims)==3
    if h==10:assert c=={'closed':2,'run':2}and len(claims)==2
    if h==12:assert c=={'closed':4}
    return G,edges,c

for h in [9,10,12]:
    I=[x for x in range(12)if x%4!=3 or (h==10 and x==3)or h==12]
    masks4=orbit([int(x in I)for x in range(12)])
    assert len(masks4)==masks[h]
    for mask in masks4:
        G,E,c=inspect(12,[i for i,b in enumerate(mask)if b])
    print('Four-track load',h,'masks',len(masks4),'per chart',sorted(c.items()))

# Stride equality and the Petersen obstruction at period six.
kept=[];tight=0
for I in combinations(range(18),12):
    W=set(I)
    if any({i,(i+4)%18,(i+8)%18}<=W for i in W):continue
    tight+=1
    if any({(i+j)%18 for j in (0,4,9,13)}<=W for i in W):continue
    kept.append(I)
assert tight==9 and len(kept)==6
for I in kept:
    assert tuple(int(i in I) for i in range(18)) in orbit([1,1,0,0,1,1]*3)
    G,E,c=inspect(18,I)
    assert len(E)==24 and Counter(E.values())=={i:6 for i in range(4)}
    graph=defaultdict(set)
    for x,y in E:
        graph[x].add(y);graph[y].add(x)
    assert len(graph)==24 and all(len(s)==2 for s in graph.values())
    todo=set(graph);cycles=[]
    while todo:
        q=[min(todo)];todo.remove(q[0])
        while graph[q[-1]]&todo:
            q.append(min(graph[q[-1]]&todo));todo.remove(q[-1])
        assert q[0] in graph[q[-1]]and len(q)==12
        assert all(G[x]&G[y]for x,y in zip(q,rot(q,2)))
        tags=[E[tuple(sorted(e))] for e in zip(q,rot(q,1))]
        assert len(set(tags[:4]))==4 and tags==tags[:4]*3
        cycles.append(q)
    assert len(cycles)==2
inds=[sum(z)for z in product(range(2),repeat=12)if not any(a*b for a,b in zip(z,rot(z,1)))]
assert max(inds)==6 and inds.count(6)==2
print('Period 6 tight masks',tight,'after obstruction',len(kept),'residual cycles 12 + 12, fifth branch <= 12')

# Local run boundaries, including the extra gap after a maximal seven.
for n in [7,8]:
    tail=[]
    for z in product(range(2),repeat=4):
        w=(1,)*n+z
        if z[0] or any(w[i]+w[i+4]+w[i+8]>2 for i in range(len(w)-8)):continue
        tail.append(z)
    assert tail==[(0,0,0,0)]
    for favored in [False,True]:
        start=n if favored else 3
        for j in range(start,start+3):
            assert 0<=j-3<n and (j+1<n if not favored else n<=j<j+1<n+4)
# Verify long-track prices over the whole allowed length range,
# for all run counts passing the internal-agreement test.
count=0
for n in range(15,169,3):
    for u in range(n//8+1):
        for w in range((n-8*u)//7+1):
            for m in range(7*u+6*w,n+1):
                h=min((n+m-3*(u+w))//2,2*n//3)
                charge(n,h,m,u=u,w=w);count+=1
print('Long-track price checks',count)
Q=3250*comb(57,3);P=168*Q
assert max(k for k in range(19)if 56-3*k not in [1,2])==17
print('Triples, slots, floor, compulsory misses, grouped cap',Q,P,11*P//18,P-11*P//18,4*(17*Q//244))
assert (11*P//18,P-11*P//18,4*(17*Q//244))==(9763086666,6212873334,26501884)
low=(103*Q-11*P//18+98)//99
assert low==320186 and 3*54<168
print('Triples with at most 102 hits, guaranteed count',low)
