"""Audit all Lean reports and independently check the numerical boundaries."""
from pathlib import Path
import re
from itertools import product
if not __debug__:raise RuntimeError("Enable assertions")
for filename,report in [("P904.lean","base.log"),("P905.lean","build.log"),("Bridge.lean","bridge.log"),("P906.lean","new.log")]:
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
    print("Lean theorem reports",filename,len(log))
from itertools import combinations
from math import comb
from random import Random
def small(d):
    N=[set() for _ in range(d*d+1)]
    def edge(a,b):
        N[a].add(b)
        N[b].add(a)
    if d==3:
        for j in range(5):
            edge(j,(j+1)%5)
            edge(5+j,5+(j+2)%5)
            edge(j,5+j)
    else:
        for i,j in product(range(5),repeat=2):
            edge(5*i+j,5*i+(j+1)%5)
            edge(25+5*i+j,25+5*i+(j+2)%5)
            for k in range(5):edge(5*i+j,25+5*k+(i*k+j)%5)
    for v,L in enumerate(N):
        assert v not in L and len(L)==d
        for a in range(v):assert len(N[a]&L)==int(a not in L)
    return N

from functools import reduce
from operator import xor
rng=Random(906)
def atoms(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def row(x,B):
    return reduce(xor,(B[i] for i in atoms(x)),0)

def multiply(A,B):
    return [row(a,B) for a in A]

def transpose(A,n):
    R=[0]*n
    for i,a in enumerate(A):
        for j in atoms(a):R[j]|=1<<i
    return R

def echelon(A):
    piv={}
    for a in A:
        while a:
            k=a.bit_length()-1
            if k not in piv:
                piv[k]=a
                break
            a^=piv[k]
    return piv

def rank(A):return len(echelon(A))

def plus(*args):return [reduce(xor,row) for row in zip(*args,strict=True)]

def restrict(A,P):
    return [sum(((A[i]>>j)&1)<<k for k,j in enumerate(P)) for i in P]

def masks(A,N):
    n=len(A)
    ed=[(i,j) for i,j in combinations(range(n),2) if j not in N[i]]
    # Compute the kernel of the sign equations on nonedges.
    equations=[0]*(2*n*n)
    for k,(i,j) in enumerate(ed):
        for a,b in ((i,j),(j,i)):
            v,=N[a]&N[b]
            equations[n*n+v*n+a]^=1<<k
            equations[a*n+b]^=1<<k
            for c in N[b]:equations[a*n+c]^=1<<k
            for c in N[a]:equations[c*n+b]^=1<<k
    h=echelon(equations)
    free=sorted(set(range(len(ed)))-h.keys())
    print("degree",len(N[0]),"dimension of formal mark space",len(free))
    for t in range(1<<len(free) if len(free)<=8 else 96):
        r=t if len(free)<=8 or t==0 else rng.getrandbits(len(free))
        x=sum(1<<free[i] for i in atoms(r))
        for i,a in sorted(h.items()):x^=((x&a).bit_count()%2)<<i
        C=[0]*n
        for k in atoms(x):
            i,j=ed[k]
            C[i]|=1<<j
            C[j]|=1<<i
        assert plus(multiply(A,C),multiply(C,A))==C
        yield C

def geometry(d):
    N=small(d)
    n=len(N)
    A=[sum(1<<x for x in s) for s in N]
    I=[1<<i for i in range(n)]
    M=plus(A,I,[(1<<n)-1]*n)
    assert multiply(A,M)==multiply(M,A)==[0]*n and multiply(M,M)==M
    k=rank(M)
    trials=0
    for C in masks(A,N):
        U=plus(M,C)
        assert plus(U,multiply(A,U),multiply(U,A))==M
        assert multiply(multiply(M,U),M)==M
        live=set()
        w=0
        for v,L in enumerate(N):
            B=restrict(U,sorted(L))
            if any(B):live.add(v)
            assert all(b.bit_count()%2==0 for b in B)
            assert rank(B)<len(set(B))
            w+=rank(B)
            for i,j in combinations(range(d),2):
                f=sum(((B[i]>>j)^(B[i]>>a)^(B[j]>>a))&1 for a in set(range(d))-{i,j})
                assert (f==0)==(B[i]==B[j])
        assert w>=k
        hits=[s&live for s in N]
        assert sum(not s for s in hits)<=2
        bags={v:{i for i,H in enumerate(hits) if i not in live and H=={v}} for v in live}
        for g in bags.values():
            assert all((U[i]>>j)&1 for i,j in combinations(g,2))
        for g,h in combinations(bags.values(),2):assert sum(len(N[i]&h) for i in g)<=1
        for _ in range(20 if d==3 else 2):
            D=[rng.getrandbits(n)&A[i] for i in range(n)]
            W=plus(U,multiply(A,D),multiply(transpose(D,n),A))
            assert multiply(multiply(M,W),M)==M
            order=list(range(n))
            rng.shuffle(order)
            piv=[]
            left=(1<<n)-1
            for i in order:
                if W[i]&left:piv.append((i,W[i]&left))
                left^=1<<i
            P=[i for i,_ in piv]
            p=len(P)
            assert k+rank(restrict(M,P))<=2*p
            F=[M[i] for i in P]+[row(y,M) for _,y in piv]
            G=transpose(F[p:]+F[:p],n)
            assert multiply(G,F)==M
            FG=multiply(F,G)
            assert [f>>p for f in FG[:p]]==restrict(M,P)
            assert rank(plus(FG,[1<<i for i in range(2*p)]))==2*p-k
            trials+=1
    print("degree",d,"projection rank",k,"switched factorizations",trials)
for d in (3,7):geometry(d)

# All graphs on six named vertices with 51 further isolated vertices.
edge=list(combinations(range(6),2))
def oddCount(H):
    return 51*sum(x.bit_count() for x in H)//2+sum(
        ((H[i]>>j)^(H[i]>>k)^(H[j]>>k))&1 for i,j,k in combinations(range(6),3))
for mask in range(1<<len(edge)):
    H=[0]*6
    for k in atoms(mask):
        i,j=edge[k]
        H[i]|=1<<j
        H[j]|=1<<i
    start=old=oddCount(H)
    r=0
    while any(H):
        v=max(range(6),key=lambda i:H[i].bit_count())
        s=H[v]
        d=s.bit_count()
        cross=sum((H[u]&~(s|(1<<v))).bit_count() for u in atoms(s))
        for i in atoms(s):H[i]^=1<<v
        H[v]=0
        now=oddCount(H)
        assert old-now==d*(56-d)-2*cross>=55
        old=now
        r+=1
    assert start>=55*r
print("All 32768 six-vertex supports extended to 57 vertices passed")
for q in range(1,163):
    for d in range(1,min(28,q)+1):
        assert d*(56-d)-2*min(q-d,d*(d-1))>=55
assert 19*163>=55*56>19*162
for g in range(3,58):assert (g-1)*(114-g)>=55*(g-1)+112
for i in range(58):assert i*i+114<=59*i+114*(i==0)+56*(i==1)
for m in range(98):
    x=(m*m+370500-228-3364*m+55)//56
    assert x>400 and x*(x-400)>50*m*(m-1)
# Independently maximize the feasible peel length in reverse, using d^2.
y=[0]
for a in range(1,66):
    y.append(max(x for x in range(1,y[-1]+59) if any(
        x<=y[-1]+d+1 and d*d<x and 65*d<=455+x for d in range(58))))
assert all(y[2*p-1519]<p for p in range(760,793))
c=[0]
for a in range(65):
    x=c[-1]
    c.append(min((65*x+520)//64,x+1+(x+9)//5))
assert (c[51],c[65])==(536,785) and all(u<=v for u,v in zip(y,c))
print("Reverse peel, exact degree check and relaxed recurrence at 65",y[-1],c[-1])
Q=3250*comb(57,3)
T=3250*comb(57,2)
E=2*((55*793+1)//2)
S=Q-E
K=(55*1520+112*98)//2
R=11*(T-K)
U=2*(111*E//110)
J=3025*T+54*U-165*E
assert all(3025*T+54*(2*(111*e//110))-165*e<J for e in range(E+2,E+112,2))
assert 165*110>54*222
score=129405276000//9-16*S
assert (E,S,K,R,U,J,score)==(43616,95051384,47288,56536832,88024,15688231656,12857541856)
print("E floor, S ceiling, K floor, R ceiling, U ceiling at floor, J ceiling, score")
print(E,S,K,R,U,J,score)
print("The small sign systems are algebraic tests only. No degree-57 host is supplied.")

