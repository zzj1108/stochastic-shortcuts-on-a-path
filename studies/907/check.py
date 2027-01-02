"""Audit all Lean reports and independently check the numerical boundaries."""
from pathlib import Path
import re
from itertools import product
if not __debug__:raise RuntimeError("Enable assertions")
for filename,report in [("P903.lean","tracks.log"),("P904.lean","base.log"),("P905.lean","build.log"),("Bridge.lean","bridge.log"),("P906.lean","new.log"),("Cert.lean","cert.log"),("Rank.lean","rank.log"),("Model.lean","model.log"),("P907.lean","study.log"),("Bounds.lean","bounds.log"),("Joint.lean","joint.log")]:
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
rng=Random(907)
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

from fractions import Fraction as Q
from functools import cache
from math import prod, factorial
from itertools import permutations
from collections import Counter
from hashlib import sha256

w0=[0]*5+[121,259,378,483,1000,960,970,978,985,990,995]+[1000]*41
w1=[0]*8+[26,122,207,283,353,418,806,956]+[1000]*41
assert len(w0)==len(w1)==57
# Use binomial integration, independently of the product in Lean.
@cache
def gain(a,b,e):
    assert a>0 and b>0
    s=Q(0)
    for k in range(1,a+1):
        c=b*k
        y=(4*Q(1,c+2)-4*Q(1,c+3)+2*Q(1,c+4)-Q(1,c+1)) if e else Q(1,c+1)
        s+=(-1)**(k+1)*comb(a,k)*y
    v=prod(Q(b*i,b*i+1) for i in range(1,a+1))
    z=prod(Q(b*i,b*i+2) for i in range(1,a+1))
    u=prod(Q(b*i,b*i+3) for i in range(1,a+1))
    r=prod(Q(b*i,b*i+4) for i in range(1,a+1))
    assert s>=0
    assert s==(Q(1,6)+v-2*z+4*u/3-r/2 if e else 1-v)
    return s

def pay(a,b,e):
    w=(w0,w1)[e][a-1]
    return (1000*(Q(1000-w,a+1+e)+w*gain(a,b,e)))//a

for e,k,t,g in [(0,111800,27,425),(1,37950,51,115)]:
    def need(a):return (k+a-1)//a+g*(t-1)
    check=[(pay(a,b,e)+pay(b,a,e)+g*(a+b)-need(a)-need(b),a,b)
        for a in range(1,58) for b in range(1,a+1)]
    assert len(check)==1653 and min(check)[0]>=0
    print("mode",e,"unordered pairs",len(check),"minimum slack and pair",min(check))
    for x in ([827] if not e else [1454,1494,1500,1522,1544,1568,1594,1612,1680,1688]):
        r=Q(x*k)-g*(Q((56+x-57*t)*x)+Q((3250-x)*t*t,4))
        print("order",x,"rank lower before rounding",r/1000000)
        assert r>1000000*{827:135,1454:154,1494:158,1500:159,1522:161,1544:163,1568:165,1594:167,1612:168,1680:172,1688:173}[x]

# Test the winning probability for every ordering on small induced sets.
def winners(H,D,e):
    n=len(H)
    B=[set(g)|{i} for i,g in enumerate(H)]
    for i,j in D:
        assert e and j not in B[i] and i not in B[j]
        B[i].add(j)
        B[j].add(i)
    r=rank([sum(1<<i for i in s) for s in B])
    got=[0]*n
    for p in permutations(range(n)):
        W={min(s,key=p.__getitem__) for s in B}
        assert len(W)<=r
        for i in W:got[i]+=1
    for i,N in enumerate(H):
        a=len(N)
        u=sum(gain(a,len(H[j]),e) for j in N)/a if a else 0
        assert Q(got[i],factorial(n))>=max(u,Q(1,a+e+1))

for k in range(16):
    P=rng.sample(range(10),7)
    H=[{j for j,y in enumerate(P) if y in small3} for small3 in [small(3)[x] for x in P]]
    D=[]
    order=rng.sample(range(7),7)
    while order:
        i=order.pop()
        if (L:=[j for j in order if j not in H[i]]):
            j=rng.choice(L)
            D.append((i,j))
            order.remove(j)
    winners(H,[],0)
    winners(H,D,1)
print("Direct pivot tests over",32*factorial(7),"orders")

def slotcheck(d):
    N=small(d)
    n=len(N)
    A=[sum(1<<i for i in s) for s in N]
    I=[1<<i for i in range(n)]
    M=plus(A,I,[(1<<n)-1]*n)
    for step in range(24):
        D=[a&rng.getrandbits(n) for a in A]
        W=plus(M,multiply(A,D),multiply(transpose(D,n),A))
        assert multiply(multiply(M,W),M)==M
        # Colour identity in the full smaller graph.
        H=plus(A,I)
        rect=multiply(multiply(H,W),H)
        sig=[1-2*(v.bit_count()%2) for v in multiply(H,W)]
        y=[sum(sig[j] for j in atoms(v)) for v in H]
        walk=sum(sig[i]*sig[j] for i in range(n) for j in N[i])
        assert sum(v*v for v in y)==d*n+sum(sig)**2+walk
        for i in range(n):
            for j in range(n):
                assert (rect[i]>>j)&1==(((M[i]>>j)&1)^(sig[i]!=sig[j]))
        wanted=sum(1 for i in range(n) for j in atoms(M[i]) if sig[i]==sig[j])
        assert 2*wanted==n*n+sum(sig)**2-2*n-d*n-walk
        edges=[(i,j) for i in range(n) for j in atoms(W[i]) if j>i]
        hit=sum((d+1)**2+y[i]*y[j] for i,j in edges)
        assert wanted<=hit
        S=[]
        for v,B in enumerate(N):
            left=sum(1<<i for i in B)
            while left:
                i=max(atoms(left),key=lambda j:(W[j]&left).bit_count())
                y=W[i]&left
                if not y:break
                S.append((1<<i,y))
                left^=1<<i
        X=[p for p,q in S]
        Y=[q for p,q in S]
        m=len(S)
        V=X+Y
        P=multiply(V,M)
        Z=multiply(P,transpose(V,n))
        for i in range(2*m):
            Z[i]^=1<<((i+m)%(2*m))
        R=rank(Z)
        assert R==2*m-rank(M)
        picks={}
        for i in rng.sample(range(2*m),2*m):
            if V[i].bit_count()==1:picks[V[i].bit_length()-1]=i
        assert len(picks)+sum(q.bit_count()>1 for q in Y)>=rank(M)
        Z0=restrict(Z,list(picks.values()))
        B0=restrict(M,list(picks))
        residual=plus(Z0,B0)
        assert max((v.bit_count() for v in residual),default=0)<=1
        assert all(residual[i]&z==0 for i,z in enumerate(restrict(A,list(picks))))
        assert rank(Z0)<=R
    print("Degree",d,"paired projections",24)

slotcheck(3)
slotcheck(7)

for q in range(1,307):
    for d in range(1,min(q,28)+1):
        drop=d*(56-d)-2*min(q-d,d*(d-1))
        assert drop>=(55 if d==1 else 104)
        if drop==104:assert d==2
assert 19*307>104*56
# Small extremal local graphs, with 51 further isolated vertices.
E6=list(combinations(range(6),2))
eq=0
rigid=0
for mask in range(1<<15):
    N=[set() for _ in range(6)]
    for a in atoms(mask):
        i,j=E6[a]
        N[i].add(j)
        N[j].add(i)
    E=51*mask.bit_count()+sum((int(j in N[i])+int(k in N[i])+int(k in N[j]))%2
        for i,j,k in combinations(range(6),3))
    n=r=0
    G=[s.copy() for s in N]
    while any(G):
        i=max(range(6),key=lambda j:len(G[j]))
        n+=1
        r+=len(G[i])>1
        for j in G[i]:G[j].remove(i)
        G[i].clear()
    assert E>=55*n+49*r
    J=[s.copy() for s in N]
    def crossing(i):
        return sum(len(J[j]-J[i]-{i}) for j in J[i])
    n2=r2=0
    while any(J):
        i=min(range(6),key=lambda j:(-len(J[j]),crossing(j),j))
        n2+=1
        r2+=len(J[i])>1
        for j in J[i]:J[j].remove(i)
        J[i].clear()
    assert E>=55*n2+49*r2+2*(r2==1)
    if r2==1 and E==55*n2+51:
        rigid+=1
        assert sorted(map(len,N)) in ([0,0,1,1,2,2],[1,1,1,1,2,2])
    if r==1 and E==55*n+49:
        eq+=1
        assert sorted(map(len,N))==[0,1,1,2,2,2]
        j=next(i for i,s in enumerate(N) if len(s)==1)
        seen=set()
        st=[j]
        while st:
            i=st.pop()
            if i not in seen:
                seen.add(i)
                st.extend(N[i])
        assert len(seen)==5
assert eq==120 and rigid==360
print("Six-point supports",1<<15,"one-heavy equality cases, smallest-index tie break",eq,"new equality cases, minimum crossings",rigid)

# A partial root with all matchings incident to two specified branches.
C=list(product(range(8),range(7)))
def move(a,t,i,y):
    j=i^a
    return j,(y+(t if i<=j else 1-t))%7
def profile(p):
    assert set(p)==set(p.values())
    seen=set()
    sizes=[]
    for x in p:
        if x not in seen:
            q=x
            m=0
            while q not in seen:
                seen.add(q)
                m+=1
                q=p[q]
            assert x==q
            sizes.append(m)
    return tuple(sorted(sizes))
rows={c:{x:move(*c,*x) for x in C} for c in C[1:]}
hist=Counter(profile(p) for p in rows.values())
assert hist=={(7,)*8:6,(14,)*4:49}
owner={(x,y):c for c,p in rows.items() for x,y in p.items()}
assert set(owner)=={(x,y) for x in C for y in C if x!=y}
turns=Counter(profile({c:owner[p[x],x] for c,p in rows.items()}) for x in C)
assert turns=={(2,)*3+(7,)*7:56}
N=[set() for _ in range(3250)]
def join(x,y):
    assert x!=y and y not in N[x]
    N[x].add(y)
    N[y].add(x)
def child(i,x):return 58+56*i+C.index(x)
for i in range(57):
    join(0,i+1)
    for x in C:join(i+1,child(i,x))
for x in C:join(child(0,x),child(1,x))
for i,p in enumerate(rows.values(),2):
    for x,y in p.items():
        join(child(0,x),child(i,x))
        join(child(1,y),child(i,x))
for i,B in enumerate(N):
    seen=set()
    for j in B:
        assert not B&N[j] and not seen&N[j]
        seen.update(N[j]-{i})
assert Counter(map(len,N))=={57:170,3:3080}
print("Partial root, no triangles or squares. Row profiles",dict(hist))
print("Turn profiles",dict(turns),"Missing branch pair matchings",comb(55,2))
# Recheck all counts and the boundary in r.
opts=[]
for n in range(828,851):
    for r in range(n+1):
        u=55*n+49*r+2*(r==1)
        if u>46640 or (not r and u%2):continue
        for m in range(828,n+1):
            s=4*m-2*(n+r)
            if s<0:continue
            if any(s>=x and 2*m<1519+z for x,z in [(1612,169),(1680,173),(1688,174)]):continue
            opts.append((u+u%2,n,r,m,s))
assert min(opts)==(46636,847,1,847,1692) and sorted(opts)[1][0]>46636
E=min(opts)[0]
S=3250*comb(57,3)-E
T=3250*comb(57,2)
J=3025*T-165*E+54*2*(111*E//110)
assert max(3025*T-165*i+108*(111*i//110) for i in range(E,E+112,2))==J
assert 165*110>54*222
a=333*95095000-27*S
assert (S,J,a,a//3+3575572000,3*E)==(95048364,15688062432,29100329172,13275681724,139908)
print("E, S, J, track bound, tail bound",E,S,J,a//3+3575572000,3*E)
print("These tests do not complete the partial graph or prove Petersen positivity.")


# Recreate both dynamic bounds without using the packed words as input.
packed=0
for b,c,shift in [(0,47,0),(6,2,12)]:
    a=[0]*361
    for q in range(29,361):
        a[q]=min(a[q-d]+d*(56-d)-2*min(q-d,d*(d-1))-55-b*(2*d-1)-c for d in range(2,29))
        assert 0<=a[q]<4096
        packed+=a[q]<<(24*q+shift)
    if b:
        assert min(a[29:359])>=29 and min(a[359:])>=8
        for q in range(2,29):
            for d in range(2,q+1):
                assert d*(56-d)-2*min(q-d,d*(d-1))>=51+12*d+29
    print("Potential",b,c,"maximum",max(a),"at 360 edges",a[-1])
assert packed==int(re.search(r'table : Nat := (0x[0-9a-f]+)',Path("Bounds.lean").read_text())[1],16)
# A second check of the colour bounds for every imbalance.
def value(delta):
    return 3250**2-116*3250-2*(455*3250+Q(delta**2,1))/65+max(0,4*(58*delta-116*914)-4*3250)
assert min(value(d) for d in range(3251))>1490*6728
assert 3250**2-230*3250>1458*6728
# Search the final integer relaxation below 50,300. Use the least permissible
# number of edges and the least number of charged roots for each tuple.
def required(x):
    from math import ceil
    return ceil((37950*x-115*((56+x-2907)*x+Q(2601*(3250-x),4)))/1000000)
bounds={x:required(x) for x in [1454,1494,1500,1522,1544,1568,1594]}
assert list(bounds.values())==[155,159,160,162,164,166,168]
for m in range(828,915):
    for n in range(m,915):
        for r in range((50299-55*n)//47+1):
            k=2*m-n-r
            assert 0<=k<=914
            if any(2*k>=x and 2*m<1519+z for x,z in bounds.items()):continue
            assert m>=840
            assert r<53 or 55*n+47*r+1453>=50300
            f=(r+55)//56
            q=max(n,(1491+k+1)//2)
            # Increasing q by one raises 12q but a new 303-block may drop
            # 21 points. Evaluate the first q and the next block boundary.
            for j in [q,n+303*((q-n)//303+1)]:
                assert 43*n+12*j+8*r+8*f+21*max(0,f-(j-n)//303)>=50300
E=50300
S=95095000-E
J=max(3025*T-165*i+108*(111*i//110) for i in range(E,E+110,2))
assert (S,J,3*E,111*95095000-9*S+3575572000)==(95044700,15687857256,150900,13275714700)
print("Joint bounds E, S, J, track bound, tail bound",E,S,J,13275714700,3*E)
print("Petersen positivity is still open.")

