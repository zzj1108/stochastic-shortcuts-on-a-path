"""Study 853. Independent exact checks, small graphs and proof-report audit."""
from itertools import combinations, product
from pathlib import Path
from collections import Counter
from math import comb
import re
if not __debug__:raise RuntimeError("Use Python without -O.")
src=Path("P853.lean").read_text()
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
def parts(n,m=2):
    if n==0:yield ()
    for j in range(m,n+1):
        for tail in parts(n-j,j):yield (j,)+tail
states=set();cnt=0
for l in parts(54):
    cnt+=1
    t=l.count(2);o=(54-len(l))%2
    w=abs(t-1+o);k=min(w,4)
    assert t<=25+2*o
    assert 3*w+2*k+5*o<=5+3*t+2*o*t
    if o==0:assert (5*k==5+3*t)==(t in (0,5))
    states.add((t,o))
print('Deranged cycle types',cnt,'distinct (t,sign)',len(states))
M=3250*3192//2
N=M*3080//3
T=M*1540//3
K=N+3*T//5
# Unbounded knapsack by row under an even sign, with a = gain relative to t=0.
gain=[0]
for j in range(1,1541):
    gain.append(max(gain[j-t]+abs(t-1)-1 for t,o in states if o==0 and 0<t<=j))
    assert 15*(3080+gain[-1])+13*(1540-j)<=67440
W=(3080+gain[1540])*M//3
assert (N,T,K,W)==(5325320000,2662660000,6922916000,7773584000)
print('Absolute K W, W-max row, K bound there',K,W,3080+gain[-1],(5*N+3*T-3*W)//2)
for r in range(3081):
    if r*(2918-r)<2*813000:assert r<=749 or r>=2169
for k in range(1125):
    if k*(3081-k)<813000:assert k<=291
for h in range(2,466,2):
    if h*(58-h)<=465:assert h<=8 or h>=50
for w in range(3,11):
    assert min(s*(58-s)for s in range(2,w+1,2))==112
    assert w*(112-w-57)>155
costs=[]
for k in [112]+list(range(156,292)):
    low=k*(3081-k) if k>112 else 112*3080-4*comb(56,2)
    costs.append((5*low-2*k*1540,15*low-2*k*1540,k))
    if k>112:assert low>=456300
a,b,c=min(costs)
assert b==min(v for _,v,_ in costs)
assert (a,b,c)==(1349040,4737040,112)
assert 134*813000>=73*a and (15*73-231)*813000>=73*b
print('O positive, K W',K-a//5,2*((15*W-b)//30))
print('All e even and O positive, K W',K-(134*813000+364)//365,2*((365*W-288*813000)//730))
assert all(i*(57-i)>=56 for i in range(1,57))
assert all(i*(57-i)>=110 for i in range(2,6))
assert 3*110>291 and 1+52+52*51>5*57
print('Arithmetic and all-even cut tests passed')
# Graph generators and binary set multiplication adapted from Study 851.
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
def mul(U,V):
    ans=[]
    for u in U:
        row=set()
        for i in u:row^=V[i]
        ans.append(row)
    return ans
def xor(*args):return [xor_sets(t)for t in zip(*args)]
def xor_sets(t):
    q=set()
    for s in t:q^=s
    return q
def cycles(d):
    assert d.keys()==set(d.values())
    un=set(d);lens=[]
    while un:
        z=min(un);i=z;length=0
        while i in un:
            un.remove(i);i=d[i];length+=1
        assert z==i
        lens.append(length)
    return lens

def graph(d):
    A=build(d);V=set(range(len(A)))
    non=[V-{v}-A[v] for v in V]
    edges=[(u,v)for u,v in combinations(V,2)if v in non[u]]
    transports={};S=[set() for v in V]
    def m(u,v):
        x,=A[u]&A[v];return x
    for u,v in edges:
        o=m(u,v)
        f={a:(o if a==o else m(a,v))for a in A[u]}
        assert len(set(f.values()))==d
        transports[u,v]=f;transports[v,u]={y:x for x,y in f.items()}
        if sum(f[a]>f[b] for a,b in combinations(sorted(A[u]),2))%2:
            S[u].add(v);S[v].add(u)
    D=[{u for u in A[o] if len(S[u]&A[o])%2}for o in V]
    B=[{u for u in A[o] if (o in D[u])!=(u in D[o])}for o in V]
    Y=xor(S,B)
    assert not any(len(y)%2 for y in Y)
    shift=non if comb(d-1,2)%2 else [set()for _ in V]
    assert xor(mul(A,Y),mul(Y,A),shift)==Y
    sep={};cent={}
    for u,v,w in combinations(V,3):
        if v in A[u] or w in A[u] or w in A[v]:continue
        chain={x:transports[w,u][transports[v,w][transports[u,v][x]]] for x in A[u]}
        L=cycles(chain)
        t=L.count(2);o=(d-len(L))%2
        assert o==((v in S[u])+(w in S[v])+(u in S[w]))%2
        if A[u]&A[v]&A[w]:
            assert L.count(1)==1
            cent[u,v,w]=(t,o)
        else:
            assert L.count(1)==3
            sep[u,v,w]=(t,o)
    def key(*a):return tuple(sorted(a))
    r={};pet=0
    for u,v in edges:
        row=[sep[key(u,v,x)]for x in non[u]&non[v] if key(u,v,x)in sep]
        assert len(row)==(d-1)*(d-2)
        p=sum(cent[key(u,v,x)][0]for x in A[m(u,v)]-{u,v})
        assert p+sum(t for t,_ in row)==comb(d-1,2)
        pet+=p;r[u,v]=sum(o for _,o in row)
    assert pet%30==0
    fans=0
    for f,(t,o) in sep.items():
        u,v,w=f
        ext=non[u]&non[v]&non[w]
        for i,j in combinations(f,2):ext=ext-A[m(i,j)]
        assert len(ext)==d*d-6*d+10
        for z in ext:
            assert o==sum(sep[key(i,j,z)][1]for i,j in combinations(f,2))%2
        if o:assert sum(r[e]-1 for e in combinations(f,2))>=len(ext)
        fans+=len(ext)
    O=sum(o for t,o in sep.values())
    assert all(z*(d*d-6*d+11-z)<=2*O for z in r.values())
    print('Degree',d,'| separated, central, fan incidences, Petersen, odd',len(sep),len(cent),fans,pet//30,O)
    print('Observed (t,bit)',sorted(Counter(sep.values()).items()))
    # Synthetic two-star patterns on both types of pair. No realization claim.
    for x,y in [(0,min(A[0])),(0,min(non[0]))]:
        leaves=A[x]^A[y];leaves-={x,y}
        F=[set() for _ in V]
        for i,j in product((x,y),leaves):F[i].add(j);F[j].add(i)
        assert xor(mul(A,F),mul(F,A))==F
        def marked(i,j):return j in F[i] and j in non[i]
        assert sum(marked(i,j)for i,j in edges)==2*(d-1)
        dist=Counter(sum(marked(i,j)for i,j in combinations(f,2))for f in sep)
        assert dist[2]==(0 if y in A[x] else 2*comb(d-1,2))
        assert dist[3]==0
        assert dist[1]==2*(d-1)**2*(d-2)-2*dist[2]
        print('Synthetic pair adjacent',y in A[x],'one/two marks',dist[1],dist[2])
for d in (3,7):graph(d)
print('PASS. No graph of degree 57 is used in the finite-model checks.')
