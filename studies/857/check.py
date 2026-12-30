"""Reproduce Study 857 using standard Python, with assertions enabled."""
from itertools import product, combinations
from collections import Counter
from pathlib import Path
import re
if not __debug__:raise RuntimeError("Enable assertions")
src=Path("P857.lean").read_text()
log=Path("build.log").read_text().splitlines()
assert not re.search(r'\b(?:sorry|admit|axiom|native_decide|unsafe|partial)\b',src)
names=re.findall(r'^#print axioms (\S+)',src,re.M)
assert len(log)==len(names)==len(set(names))==src.count('theorem ')
for line,name in zip(log,names):
    assert line.startswith("'"+name+"' ")
    if not line.endswith('does not depend on any axioms'):
        ax=line.split("depends on axioms: [")[1].removesuffix("]").split(", ")
        assert set(ax)<={'Classical.choice','propext','Quot.sound'}
print('Lean axiom reports audited',len(log))
assert len(names)==49
# Construct columns in the order of coefficient triples.
F=range(7)
code=[(a,b,0) for b in range(6) for a in F]+[(a,a,c)for c in (1,2) for a in F]
panels=[[(a+b*t+c*t*t)%7 for a,b,c in code] for t in range(5)]
assert all(list(Counter(p).values())==[8]*7 for p in panels)
U=range(56)
types=Counter()
for t,u in combinations(range(5),2):
    pairs=list(zip(panels[t],panels[u]))
    margins=Counter(pairs)
    assert 1 in margins.values()
    size=len(margins)
    types[size]+=1
    assert size in (43,44)
    for d,e in product(F,repeat=2):
        moved={((a+d)%7,(b+e)%7) for a,b in margins}
        assert (moved==set(margins))==(d==e==0)
print('Pair support sizes and frequencies',sorted(types.items()))
dist=Counter(sum(p[x]==p[y]for p in panels)for x,y in combinations(U,2))
assert max(dist)==2
print('Agreements for distinct column pairs',sorted(dist.items()))
votes=Counter()
for x,y,z in product(U,repeat=3):
    if x==y:continue
    n=sum(p[x]!=p[y] and p[x]==p[z] for p in panels)
    assert (n>=3)==(x==z)
    votes[x==z,n]+=1
print('Vote histogram by return',sorted(votes.items()))
assert sum(votes.values())==172480
# A return-free full cycle is mixed on all five readings.
order=[1,0]+list(range(2,56))
P=[order[(order.index(x)+1)%56]for x in U]
assert all(P[P[x]]!=x for x in U)
assert all(len({(p[P[x]]-p[x])%7 for x in U})>1 for p in panels)
print('56-cycle, all five mixed, no square return')
# Arithmetic of the domination argument, independently by finite ranges.
for s in range(65):
    for t in range(1,s-54):
        if t==9:
            assert s==64 and 7*t<s and s>=8*8
        if t<=8:assert t*t+8+(t-1)%7<=9*t
    if 55*s>=3136:
        lower=(s+39)*s
        upper=9*55*s-8*3136
        assert lower>upper or (s==64 and lower==upper and (55*s-3136)%7==6)
        print('size, second moment lower and upper',s,lower,upper)
assert 92625*65==6020625 and 92625*3136==2*145236000
def build(q):
    N=[set()for _ in range(q*q+1)]
    def add(i,j):
        N[i].add(j);N[j].add(i)
    if q==3:
        pairs=list(combinations(range(5),2))
        for i,j in combinations(range(10),2):
            if not set(pairs[i])&set(pairs[j]):add(i,j)
    else:
        for i,j in product(range(5),repeat=2):
            add(5*i+j,5*i+(j+1)%5)
            add(25+5*i+j,25+5*i+(j+2)%5)
            for k in range(5):add(5*i+j,25+5*k+(i*k+j)%5)
    assert all(len(a)==q for a in N)
    assert all(len(N[i]&N[j])==int(j not in N[i])for i,j in combinations(range(len(N)),2))
    return N

def measure(H,K):
    n=len(H);d=len(next(iter(H.values())))
    direct=units=starts=0
    support=set()
    for x in H:
        assert len(K[x])==d and x not in K[x] and all(x in K[y]for y in K[x])
        D=len(H[x]&K[x])
        # Assign every non-direct edge to a unique two-step route.
        count=Counter()
        for y in K[x]-H[x]:
            w,=H[x]&H[y]
            count[w]+=1
        assert all(count[w]==len(H[w]&K[x])for w in H[x])
        e=sum(n-1 for n in count.values())
        direct+=D;units+=e;starts+=int(e>0)
        assert d-len(count)==D+e
        if D+e:support.add(x)
    for w in H:
        degrees=[len(K[x]&H[w])for x in H[w]]
        assert sum(degrees)%2==0 and H[w]&support
    assert direct+2*units>=n
    return direct,units,starts,len(support)
def host(q):
    N=build(q);seen=Counter()
    edges=raw=0
    for z in range(len(N)):
        for t in sorted(N[z]):
            if t<z:continue
            edges+=1
            I=sorted(N[z]-{t});B=sorted(N[t]-{z})
            grid={(i,a):next(iter(N[i]&N[a]))for i in I for a in B}
            rev={v:u for u,v in grid.items()}
            assert len(rev)==(q-1)**2
            H={x:{rev[u]for u in N[v] if u in rev}for x,v in grid.items()}
            K={x:set()for x in H}
            for (i,a),row in H.items():
                assert {j for j,b in row}==set(I)-{i} and {b for j,b in row}==set(B)-{a}
                for j,b in row:K[i,b].add((j,a))
            for x,y in product(H,repeat=2):
                assert len(H[x]&H[y])+int(y in H[x])==(q-1)*(x==y)+1-(x[0]==y[0])-(x[1]==y[1])
            raw+=measure(H,K)[0]
            for i,j in combinations(I,2):
                for a,b in combinations(B,2):
                    W=frozenset([z,t,i,j,a,b,grid[i,a],grid[i,b],grid[j,a],grid[j,b]])
                    cubic=len(W)==10 and all(len(N[x]&W)==3 for x in W)
                    assert cubic==((j,b)in H[i,a] and (j,a)in H[i,b])
                    if cubic:seen[W]+=1
            if q==7 and edges==1:
                # Independent K relabellings deliberately break the rectangle interpretation.
                from itertools import permutations
                sample=Counter()
                for perm in permutations(B):
                    rename={(i,a):(i,b) for i in I for a,b in zip(B,perm)}
                    L={rename[x]:{rename[y]for y in K[x]}for x in K}
                    sample[measure(H,L)]+=1
                assert sum(sample.values())==720 and any(e>0 and s>0 for d,e,s,h in sample)
                print('Auxiliary K relabellings (direct, excess, repeated, support)',sorted(sample.items()))
    assert all(m==15 for m in seen.values()) and raw==60*len(seen)
    assert len(seen)=={3:1,7:525}[q]
    print('Host degree, edges, Petersen vertex sets, direct',q,edges,len(seen),raw)
for q in (3,7):host(q)
print('No degree-57 host constructed or assumed to exist.')
