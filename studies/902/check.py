"""Audit all Lean reports and independently check the numerical boundaries."""
from pathlib import Path
import re
from itertools import product
if not __debug__:raise RuntimeError("Enable assertions")
for filename,report in [("P902.lean","build.log")]:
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
def rot(L,i):
    i%=len(L)
    return L[i:]+L[:i]
def orbit(L):
    return {tuple(rot(W,i)) for W in (L,L[::-1]) for i in range(len(L))}

# Build the nine-vertex state, perform both flips preserving a pentagon,
# then recover the new cores by degrees, with no prescribed order.
def pair(a,b):
    return tuple(sorted((a,b)))
state={pair(i,(i+1)%6) for i in range(6)}|{pair(i,6+i%3) for i in range(6)}
def core(S):
    deg=Counter(v for e in S for v in e)
    return {v for v,d in deg.items() if d==3}
def targets(S,arc):
    return [e for e in S if set(e)<=core(S)&arc and
        all(sum(x in f and set(f)<=core(S)&arc for f in S)==2 for x in e)]
def flip(S,i,j):
    tips=set(range(6,9))-{i}
    return {e for e in S if i not in e}|{pair(j,t) for t in tips}
for t in range(6):
    a,b,c,d,e,f=rot(list(range(6)),t)
    arc={f,a,b,c,6+c%3}
    assert targets(state,arc)==[pair(a,b)]
    for v,lost,retained in [(a,b,{a,c,d,f}),(b,a,{b,c,e,f})]:
        i=6+lost%3
        S=flip(state,i,9)
        assert core(S)&core(state)==retained
        assert len(targets(S,arc))==1
        assert v not in targets(S,arc)[0]
        tips={x for x in range(10) if x!=i and x not in core(S)}
        back={edge for edge in S if 9 not in edge}|{pair(i,x)for x in tips-{9}}
        assert back==state
print('Reconstructed pentagon slides and inverses',12)
# Try all long-edge subsets on all 64 core mark masks.
for marks in product((0,1),repeat=6):
    q=sum(marks[i-1]*marks[(i+1)%6] for i in range(6))
    assert 2*q==sum(marks[i]*(marks[i-2]+marks[(i+2)%6]) for i in range(6))
    E=sum(marks[i] and not any(marks[j%6]for j in range(i+2,i+5)) for i in range(6))
    for edge in product((0,1),repeat=6):
        if not any(marks):continue
        total=B=both=0
        for i,t in enumerate(edge):
            if not t:continue
            a,b,c,d,e,f=rot(marks,i)
            total+=2+int(not(a or c or d or f))+int(not(b or c or e or f))
            B+=int(not a and (b or f))+int(not b and (a or c))
            both+=a*b
        assert total<=4*B+2*both+6*E
print('Core mark / long-edge patterns',64**2)

def measures(w):
    m=sum(x==y for x,y in zip(w,rot(w,1)))
    q=sum(x==y==z for x,y,z in zip(w,rot(w,1),rot(w,2)))
    return max(Counter(w).values()),m,q
children9=[]
for flags in product([0,1],repeat=9):
    if any(x*y for x,y in zip(flags,rot(flags,2))):continue
    b=sum(flags)
    E=sum(not any(rot(flags,i)[1:4]) for i in range(9))
    assert 2*b+E<=9 and b<=4
    if min(flags[::3]):assert b==3 and not E
    children9.append((b,E))
c=0
for w in words(9):
    if any(x==y for x,y in zip(w,rot(w,4))):continue
    h,m,q=measures(w)
    c+=1
    if h==4:assert m>=3 and q>=2
    for b,E in set(children9):
        assert 240*h+432+18*b+2*m+6*E<=1296+48*m+18*q
    for j in range(3):
        if all(w[i]!=w[i-1]for i in range(j,9,3)):
            assert h<=3 and 240*h+432+54+90+2*m<=1296+48*m+18*q
print('Period 3 partitions and internal mark masks',c,len(children9))

def fee(w):
    x,y,z,t,u,v=w
    def end(a,b,c,d):
        return 4 if b in (a,c) else int(c!=d)
    return 0 if y==u else end(x,y,z,t)+end(v,u,t,z)
def binary(w):
    # Distinct fresh colours on all misses.
    return fee(tuple(0 if h else j+1 for j,h in enumerate(w)))
count=0
for w in words(6):
    for a in range(max(w)+2):
        extras=sum(w[i]==w[i+1]!=a for i in (0,1,3,4))
        assert fee(w)<=binary([i==a for i in w])+4*extras
        count+=1
print('Six letters with a distinguished colour',count)
def delta(w):
    return binary(w)-20+30*w[0]-18*all(w[:3])
# Derive the potential as maximum path weights from zero starts.
V=list(product((0,1),repeat=5))
p={v:0 for v in V}
for j in range(33):
    nxt=p.copy()
    for v in V:
        for b in range(2):
            w=v+(b,)
            nxt[w[1:]]=max(nxt[w[1:]],p[v]+delta(w))
    if p==nxt:break
    p=nxt
else:raise AssertionError('positive cycle')
assert list(p.values())==[32,32,32,35,27,27,30,30,27,27,27,30,20,20,24,24,20,20,15,15,15,15,10,10,5,5,0,0,8,8,4,4]
def slack(w):
    return p[w[1:]]-p[w[:-1]]-delta(w)
assert min(slack(w)for w in product([0,1],repeat=6))==0
w=(0,)*4+(1,)*8+(0,)*4
assert sum(slack(w[i:i+6])for i in range(9))==78
print('Potential from 64 arcs, rounds and reserved slack',j,78)

masks=Counter()
for n in (12,15,18):
    ct=0
    for w in product([0,1],repeat=n):
        if n==12:
            if any(sum(w[i::4])==2 for i in range(4)):continue
            masks[sum(w)]+=1
        elif any(x*y*z for x,y,z in zip(w,rot(w,4),rot(w,8))):continue
        ct+=1
        h=sum(w)
        m=sum(w[i]*w[i-1] for i in range(n))
        q=sum(w[i]*w[i-1]*w[i-2] for i in range(n))
        B=sum(binary(rot(w,i)[:6]) for i in range(n))
        price=144*n+48*m+18*q-240*h
        if n==12 and h>=9:
            assert price+{9:138,10:212,12:360}[h]>=B
            continue
        sizes=Counter()
        for i in range(n):
            if w[i] and not w[i-1]:sizes[rot(w,i).index(0)]+=1
        assert price>=B+222*sizes[8]+144*sizes[7]
    print('Cyclic masks before any further host restrictions',n,ct)

# The following reconstruction is adapted from Study 901.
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

# Independently optimize the three minimal run counts for each k,h.
from math import ceil
events=[]
for k in range(3,57):
    for h in range(1,3*k+1):
        ell=0 if h>=k else 3*ceil(k/h)
        assert 51*k<=84*h+140*ell
        if 51*k==84*h+140*ell:events.append((k,h,ell))
print('Lower supporting line, equality data (k, h, changes)',events)
Q=3250*comb(57,3)
N=168*Q
pent=3250*57*56**2//10
Lmin=15*pent
Hmax=(72*N-Lmin)//120
Hmin=(17*N-140*Lmin+83)//84
assert 17*N==4*67897830000 and Hmin==1780870000 and Hmax==9578314200
assert (101*Q-Hmax+96)//97==270937
print('N, minimum L at P=0, before the 55-row improvement',N,Lmin,Hmin,Hmax)
print('Compulsory misses, gain over Study 901',N-Hmax,11*N//18-Hmax)

# Minimize H_i + 2 L_i by period partition, allowing the transpositions
# to spend no open positions. The side bound is applied to each part.
def track_cost(k):
    return min(h+2*(0 if h==k else 3*ceil(k/h)) for h in range(1,k+1))
def parts(n,k=3):
    if n==0:
        yield ()
    for x in range(k,n+1):
        for p in parts(n-x,x):yield (x,)+p
profile=[]
for f in range(29):
    for p in parts(56-2*f):
        cost=sum(map(track_cost,p))
        profile.append((cost,p,f))
        if f==0:
            assert cost>=37
            if cost<39:assert p==(56,)
        else:
            assert 3*cost>=112-4*f and cost+6*f>=42
assert all(53*track_cost(k)>=36*k for k in range(3,54))
print('Period partitions including closed cycles',len(profile))
out=[]
for h in range(1,57):
    for ell in range(20):
        if h+2*ell>38:continue
        if ell < (3*ceil(56/h) if h<56 else 0):continue
        out.append((h,ell))
        d=ell//3
        assert d*h>=56 and (d-1)*h<56
        for lengths in product(range(1,h+1),repeat=d):
            if sum(lengths)!=56:continue
            assert min(lengths)>(h//2)
            if h==19:assert set(lengths)=={18,19}
            if h==14:assert set(lengths)=={14}
            if h==20:assert min(lengths)>=16
assert out==[(14,12),(19,9),(20,9)]
print('Low scores, (h, changes)',out)
# Enumerate the possible one-edge exception to odd degree sum.
for v in range(57):
    poss={a+b for a in range(4) for b in range(4)if 18*a+19*b+v==56}
    assert len(poss)<=1
    for x,y in product(poss,repeat=2):assert (53*3+x+y+2*(v>0))%2==1
for j in range(5):
    for k in range(j+1):
        if j+k>=5:continue
        assert k<2 or k==j==2
pairs=3250*comb(57,2)
assert 2040*pairs==3*3527160000 and 3527160000-2*Lmin==1784328000
print('Coupled bound H+2L+60P, implied minimum H at P=0 and L minimum',3527160000,1784328000)
