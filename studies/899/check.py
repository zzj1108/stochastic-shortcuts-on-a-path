"""Audit all Lean reports and independently check the numerical boundaries."""
from pathlib import Path
import re
from itertools import product
if not __debug__:raise RuntimeError("Enable assertions")
for filename,report in [("P899.lean","build.log")]:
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

# Work directly with all three mask bits. At the endpoint give every
# non-mask colour the maximum possible number of edges, simultaneously.
cnt=0
for rgb in product(range(27),repeat=3):
    if sum(rgb)>26:continue
    T=sum(a*b for a,b in combinations(rgb,2))
    for mask in range(1,8):
        if any(x<2 and mask>>i&1 for i,x in enumerate(rgb)):continue
        fee=sum(2*x for i,x in enumerate(rgb) if not mask>>i&1)
        assert fee+4*len(list(combinations(range(mask.bit_count()),2)))<=T
        cnt+=1
print("Endpoint profiles",cnt)

# A hub can have either one or two paths. Try all nonempty disjoint
# masks and every ownership (the value -1 denotes an outside edge).
hc=0
for k in (2,3):
 for masks in product(range(1,8),repeat=k):
    if any(a&b for a,b in combinations(masks,2)):continue
    for labels in product(range(-1,3),repeat=k):
        need=sum(j<0 or not (b>>j&1) for b,j in zip(masks,labels))
        paid=len(set(labels)-{-1})
        assert k-1<=need+paid*(paid-1)//2
        hc+=1
print("Hub profiles",hc)

# Original sizes, single-sided losses, exceptional column and possibly
# lost direct match. Compute the product lower bounds without a cost formula.
def products(L,shared,cut):
    for r,s in product((18,19),(L-1,L)):
        if shared and (r,s)!=(18,L-1):continue
        if not shared and r+s<18+L:continue
        for m in range(min(r,s)+1):
            for drop in range(cut+1):
                for hit in range(drop+1):
                    if 0<=m-hit<=min(r,s-drop):
                        yield (m,drop,hit,r*(s-drop)-2*min(r,s-drop)-(m-hit))
worst={};pc=0
for i,j,k in product(range(2),repeat=3):
 for a,b in product(products(19,i,0),products(17,j,k)):
    m,_,_,X=a
    n,drop,hit,Y=b
    if i*j*k and m==18 and drop and not hit:continue
    # At most one AB path via C is set aside. Allow the loss even
    # in some cases where the configuration cannot realize it.
    W=X+Y-k+4*(i+j+k)
    da=max(0,18-m)
    db=max(0,16-n)
    assert W>=506+da+db-bool(da*db)
    if i*j*k==0:assert W>=513+da+db
    worst[m,n]=min(worst.get((m,n),10000),W)
    pc+=1
print("Trim and matching profiles",pc,"minimum guaranteed cost",min(worst.values()))
def F(n):return max(0,n*(n-5)//2)
keys=(506,507,512,520,523,528,529)
best=[]
for J in keys:
    best.append(min(F(a)+F(b)+F(c) for a,b,c in product(range(20),range(18),range(18))
                    if max(worst[a,b],worst[a,c])<=J))
print("Relaxed product minima at",keys,best)
assert best==[293,252,152,56,31,3,0]
assert [14*(16-5),16*(16-5)]==[154,176]
assert 154+154+176==484
assert 160*506==80960 and 640*506==323840 and 160*154==24640

# Test branch geometry on small graphs specified completely here.
# No existence assumptions of degree 57 enter this run.
def petersen():
    V=list(combinations(range(5),2))
    return {u:{v for v in V if set(u).isdisjoint(v)} for u in V}
def degree7():
    G={u:set() for u in product(range(2),range(5),range(5))}
    for a,x,y in G:
        u=(a,x,y)
        for d in (-1,1):G[u].add((a,x,(y+d*(1+a))%5))
        if not a:
            for k in range(5):
                v=(1,k,(x*k+y)%5)
                G[u].add(v)
                G[v].add(u)
    return G
def audit(G,h):
    assert len(G)==h*h+1
    for u in G:
        assert u not in G[u] and len(G[u])==h
        assert all(u in G[v] for v in G[u])
    num=0; forced=Counter()
    def common(a,b):
        t,=G[a]&G[b]
        return t
    for z,w in combinations(G,2):
        if w in G[z]:
            assert not G[z]&G[w]
            continue
        v=common(z,w)
        pairs=[(p,common(p,w))for p in G[z]-{v}]
        assert {q for p,q in pairs}==G[w]-{v}
        for (p,q),(r,s) in combinations(pairs,2):
            x=common(p,s);y=common(r,q)
            assert x not in G[v] and y not in G[v]
            k=common(v,x);l=common(v,y)
            assert {k,l}.isdisjoint((z,w))
            num+=1
            if k!=l:continue
            out=[z,p,q,w,v];inside=[r,x,y,s,k]
            assert len(set(out+inside))==10
            for i in range(5):
                assert out[(i+1)%5] in G[out[i]]
                assert inside[i] in G[out[i]]
                assert inside[(i+2)%5] in G[inside[i]]
            forced[frozenset(out+inside)]+=1
    assert all(n==30 for n in forced.values())
    print("Degree",h,"reversal tests",num,"equal branches",sum(forced.values()),"distinct copies",len(forced))
    return num,len(forced)
assert audit(petersen(),3)==(30,1)
assert audit(degree7(),7)==(15750,525)
