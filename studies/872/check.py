"""Audit all Lean reports and independently check the numerical boundaries."""
from pathlib import Path
import re
if not __debug__:raise RuntimeError("Enable assertions")
src=Path("P872.lean").read_text()
assert not re.search(r'\b(unsafe|partial_fixpoint|admit|axiom|sorry|native_decide)\b',src)
names=re.findall(r'^#print axioms (.+)$',src,re.M)
log=Path("build.log").read_text().splitlines()
decl=re.findall(r'^(?:@\[simp\] )?theorem (\w+)',src,re.M)
assert len(names)==len(set(names))==len(log)==len(decl)
for a,n,s in zip(decl,names,log):
    assert a==n.split('.')[-1] and s.startswith("'"+n+"' ")
    if s.endswith('does not depend on any axioms'):continue
    deps=s.split('depends on axioms: [')[1].removesuffix(']').split(', ')
    assert set(deps)<={'Classical.choice','propext','Quot.sound'}
print("Lean theorem reports",len(log))
from itertools import combinations
from collections import Counter
from math import comb
# Compare the actual Lean neighbour table to an independent construction.
R=range(21)
G=[set() for _ in R]
def edge(i,j):
    assert i!=j and j not in G[i]
    G[i].add(j)
    G[j].add(i)
def child(p,i):return 5+4*p+i%4
for p in range(4):
    edge(0,1+p)
    for i in range(4):
        edge(p+1,child(p,i))
        if p:
            edge(child(0,i),child(p,i))
            edge(child(p,i),child(p%3+1,i+1))
assert sum(map(len,G))==88
for i,j in combinations(R,2):assert len(G[i]&G[j]) <= (0 if j in G[i] else 1)
T=[{j for j in R if i!=j and j not in G[i] and not G[i]&G[j]} for i in R]
def table(name):
    import ast
    t=src.split("def "+name+" : Pos → List Pos\n")[1].splitlines()[:21]
    return [set(ast.literal_eval(w.split('=>')[1]))for w in t]
assert G==table('near') and T==table('far')
assert all(not T[i]&T[j] for i in R for j in T[i])
print('21 vertices, 44 edges, far pairs',sum(map(len,T))//2,'no far triple')
# All possible supports at a root of degree 4 or 5.
for k in (4,5):
    faces=list(combinations(range(k),3))
    stats=Counter()
    for mask in range(1,2**len(faces)):
        used=[s for i,s in enumerate(faces)if mask>>i&1]
        deg=Counter(x for s in used for x in s)
        pairs=Counter(z for s in used for z in combinations(s,2))
        if len(deg)<k or min(pairs.values())<2:continue
        stats[len(used)]+=1
        assert min(deg.values())>=3
        if min(deg.values())==3:
            for a in deg:
                if deg[a]==3:
                    assert len({b for s in used if a in s for b in s if b!=a})==3
    assert min(stats)==(4 if k==4 else 6)
    print('degree',k,'face-count histogram',sorted(stats.items()))
N=3250*57//2 * (56**2*55//2)//3
assert N==2662660000 and divmod(N,270)==(9861703,190)
print('states',N,'component threshold',N//270+1)
for n in range(10,270,10):
    for a in range(n//8+1):
        for b in range(n//10+1):
            if a==0:
                if b<27:continue
            elif b+a<29 or 4*a>b*((b-1)//3):continue
            assert 16*a+20*b>2*n
print('excluded all positive multiples of ten below 270 for open components')
