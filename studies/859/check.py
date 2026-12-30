"""Reproduce Study 859 using standard Python, with assertions enabled."""
from itertools import product, combinations
from collections import Counter
from pathlib import Path
import re
if not __debug__:raise RuntimeError("Enable assertions")
src=Path("P859.lean").read_text()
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

from itertools import permutations
from math import ceil
assert len(names)==68
# A real grid of side six. G has no edges on this host. Use selected
# subgraphs of the larger crossed graph D to exercise the projection bound.
N=build(7)
def trial(i,z):
    rows=sorted(N[i]-{z});cols=sorted(N[z]-{i})
    A={(r,c):next(iter(N[r]&N[c]))for r,c in product(rows,cols)}
    V=set(A.values())
    H={x:N[x]&V for x in V}
    assert len(V)==36 and all(len(H[x])==5 for x in V)
    for x in V:
        for y in V:
            assert sum((2*(u in H[x])+(u==x))*(2*(u in H[y])+(u==y))for u in V)==(
                25*(x==y)+4*(1-int(bool((N[x]-V)&(N[y]-V))) - int(x==y)))
    def select(R,C,T):
        F=[(T[r,a],T[r,b]) for r in R for a,b in permutations(C,2)
           if (T[r,a]+3*T[r,b]+z)%7>1]
        P={(x,y):int(y in H[x])for x in V for y in V}
        fg=set(F)
        T2={(x,r):next(T[r,c]for c in C if T[r,c] in H[x]) for x in V for r in R if x not in N[r]}
        arcs=[((x,y),w)for x,y in F for r in R if x not in N[r]
               if (w:=(T2[y,r],T2[x,r]))in fg]
        assert all((b,a) in set_arcs for set_arcs in [set(arcs)]for a,b in arcs)
        hits=Counter((a,d)for (a,b),(c,d) in arcs)
        X=Counter(a for a,b in F);Y=Counter(b for a,b in F)
        L=len(arcs);m=len(F);B=sum(d//2*2 for d in Counter(u for u,v in arcs).values())
        assert all(q<=min(X[a],Y[d])*P[a,d]for (a,d),q in hits.items())
        p=m-len(X);q=m-len(Y)
        for W,Z in ((X,Y),(Y,X)):
            assert B<=sum((len(H[x]&Z.keys())//2)*2 for x in W)+2*p*q
        layers=lambda W:[set(x for x in V if W[x]>=k)for k in range(1,6)]
        X,Y=layers(X),layers(Y)
        T=sum(6*(2*sum(len(H[x]&y)for x in a)+len(a&y))-len(a)*len(y)for a,y in zip(X,Y))
        assert 12*L-m*m<=T<=30*m
        return m,T,X,Y
    m,t,X,Y=select(rows,cols,A)
    n,u,R,S=select(cols,rows,{(c,r):a for (r,c),a in A.items()})
    both=lambda X,Y:sum(len(x&y)for x,y in zip(X,Y))
    assert 32*(t+u)<=30*(81*(m+n)-112*both(X,R)+14*both(Y,S))
    assert 32*(t+u)<=30*(81*(m+n)-112*both(Y,S)+14*both(X,R))
for i in range(50):
    for z in sorted(N[i]):trial(i,z)
print("350 Hoffman-Singleton grids, both projections of selected crossed subgraphs passed")
# Build all flags explicitly from the original permutations, with no
# quotient by translations. Use a search in each graph to count components.
h=[0,36,8,13,50,12,52,39,9,15,23,25,1,34,26,53,21,27,18,32,2,7,37,10,16,42,11,51,28]
h+=[56-v for v in h[1:28][::-1]]
inv=[h.index(i)for i in range(56)]
assert all(h[-x]%56==(-h[x])%56 for x in range(56))
assert all((h[a]+h[b]-h[(a+b)%56])%56 for a,b in product(range(1,56),repeat=2) if (a+b)%56)
assert h[1]+h[2]!=0 and h[1]!=h[2]
def model(f,g):
    F={(x,a,s):[] for x in range(56)for a,s in permutations(range(56),2)}
    for x in range(56):
        for a,j in permutations(range(56),2):
            Q=lambda a,j,x:(x+f[(j-a)%56])%56
            q=Q(a,j,Q(a,j,x))
            if q==x:continue
            s=(j-g[(q-x)%56])%56;d=(a+g[(q-x)%56])%56
            assert Q(s,j,x)==q==Q(a,d,x)
            F[x,a,s].append((q,j,d))
    components=Counter();seen=set();m=B=0
    for v in F:
        if v in seen or not F[v]:continue
        todo=[v];seen.add(v);c=0
        while todo:
            x=todo.pop();c+=1
            assert len(F[x])==len(F[v])==len(set(F[x]))
            B+=len(F[x])//2*2
            for y in F[x]:
                assert x in F[y]
                if y not in seen:seen.add(y);todo.append(y)
        if c>2:m+=c
        components[c,len(F[v])]+=1
    print("56 model: m, B, (order,degree) with counts",m,B,sorted(components.items()))
    assert max(components)==(3136,4) and components[3136,4]==2
    return m,B
assert model(h,inv)==(43904,100352)
assert model(inv,h)==(47040,106624)
# Independent integer bounds, using the actual optimal sum of 56 squares.
def squares(s):
    v,w=divmod(s,56)
    return (56-w)*v*v+w*(v+1)**2
for t,x,y in product(range(56),range(2),range(2)):
    u=2*t+y;d=t//2*2
    assert u*u+400*x+80+y>=52*x*d+18*u
    assert u*u+2384*x+5184-y>=60*x*d+144*u+32*x*y
def best(m):
    ans=0
    for p in range(m+1):
        if (1470*m+3*m*(m-p))//196<=ans:break
        for q in range(p+1):
            a=m-p;b=m-q;I=max(a+b-3136,0)
            C=min(m*a,m*b,a*b+p*q)
            limits=[(1470*m+3*C-98*I)//196]
            for i,j in [(a,b),(b,a)]:
                M=225*j+4*j*j-8*squares(j)
                limits.extend([(M+400*i+80*3136+j-18*111*j)//52+2*p*q,
                               (M+2384*i+5184*3136-j-144*111*j-32*I)//60+2*p*q])
            ans=max(ans,2*(min(limits)//2))
    return ans
for m in range(2342):
    cap=(1470*m+3*m*m-98*max(2*m-3136,0))//392*2
    if m in [270,271,272,273,2339,2340,2341]:
        cap=best(m)
        print("m, arithmetic B ceiling",m,cap)
    if m<=272:assert cap<=3134
    assert 2197*(cap-1396)<=99178*max(m-144,0)
for w in range(2199):
    z=max(0,-(-(2197*99180-99178*w)//(12*2197)))
    assert w+z>=2198
    assert w*99180+12*2197*z>=2197*99180
assert 2198*3250==7143500 and 2197*99180*3250==708169995000
assert -(-(708169995000-99180*55249)//263640)==2665341
assert 708169995000==2686125*263640
assert -(-(178752*196)//2286)-8208==7119 and 7119*3250==23136750
assert -(-(32*98*7744-1470*(81*560-112*270))//(1470*14))==101
assert -(-(91*98*7744-735*267*280)//(735*98))==196
print("All numerical checks passed. No degree-57 Moore graph assumed as test data.")
