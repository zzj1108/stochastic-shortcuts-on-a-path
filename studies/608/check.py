"""Independent rational verification. No optimizer or third-party library."""
import json
from fractions import Fraction as Q
from itertools import combinations_with_replacement as cmb, permutations, product
from pathlib import Path
assert __debug__
I=range(5)
fac=lambda x:x*(x-1)
def fee(t):return fac(t) if t<5 else 0
def component(v,u):
    ans=[6*fee(sum(u)),0,0,0]
    for t,w in zip(u,v):ans[{2:1,3:2}.get(w,3)]+=(1 if sum(u)==5 else -1)*fee(t)
    return ans
def scalar(x,y):return sum(i*j for i,j in zip(x,y,strict=True))
def entries(rows):
    x={i:Q(a) for i,a in (s.split('=') for s in rows)}
    assert len(x)==len(rows)
    return x
def validate(v,X):
    assert all(w>=0 and len(u)==5 and sum(u)<=5 and all(0<=3*t<=5*m for t,m in zip(u,v)) for u,w in X.items())
    for i in I:
        u=tuple(int(j==i) for j in I)
        X[u]=270*v[i]-sum(a[i]*w for a,w in X.items())
        assert X[u]>=0
        if v[i]==3:assert sum(w for a,w in X.items() if a[i]==5)<=3
    X[(0,)*5]=2970-sum(X.values())
    assert min(X.values())>=0
    for i,j in product(I,repeat=2):
        assert sum(w*a[i]*(a[j]-(i==j)) for a,w in X.items())==20*v[i]*(v[j]-(i==j))
    return X
schemes=[(1,5,15,6),(1,6,6,6),(1,5,15,9),(1,5,12,6)]
profiles=[v for v in cmb(range(11),5) if sum(v)==11]
data=json.loads(Path('duals.json').read_text())
assert [tuple(r['v']) for r in data]==profiles and len(data)==36
total=0
for v,row in zip(profiles,data):
    U={u for u in product(*(range(min(5,5*x//3)+1) for x in v)) if 2<=sum(u)<=5}
    M={'M%d%d'%(i,j):20*v[i]*(v[j]-(i==j)) for i,j in cmb(I,2)}
    L={'L%d'%i:270*v[i] for i in I}
    T={'T%d'%i:3 for i in I if v[i]==3}
    rhs=M|T|L
    def terms(u):
        return {'M%d%d'%(i,j):u[i]*(u[j]-(i==j)) for i,j in cmb(I,2)}|{'T%d'%i:int(u[i]==5) for i in I if v[i]==3}|{'L%d'%i:u[i] for i in I}
    for a,o in zip(schemes,row['Q'],strict=True):
        X={tuple(map(int,u)):w for u,w in entries(o['primal']).items()}
        assert X.keys()<=U and len(X)==o['positive'] and min(X.values())>0 and len(U)==o['types']
        validate(v,X)
        Y=entries(o['dual'])
        assert Y.keys()<=rhs.keys() and all(y<=0 for h,y in Y.items() if h not in M)
        cost=lambda u:scalar(a,component(v,u))
        val=sum(w*cost(u) for u,w in X.items())
        assert val==Q(o['V'])==sum(y*rhs[h] for h,y in Y.items())
        assert all(sum(w*component(v,u)[i] for u,w in X.items())==Q(t) for i,t in enumerate(o['components']))
        tight=0
        for u in U:
            t=terms(u)
            gap=cost(u)-sum(y*t[h] for h,y in Y.items())
            assert gap>=0 and gap*X.get(u,0)==0
            tight+=int(gap==0)
            total+=1
        assert tight==o['tight']
assert total==10504
def minimum(s,h):return min(Q(o['Q'][s]['V']) for v,o in zip(profiles,data) if 5-v.count(0)<=h)
assert [minimum(i,5) for i in range(4)]==[1000,480,-3000,880]
assert [minimum(0,h) for h in range(2,6)]==[2400,2400,1800,1000]
v=(2,2,2,2,3)
for j,d in enumerate([[0,-4,-12,2,0,2,-1],[-6,-24,6,-2,6,-2,-1],[0,-12,0,-6,0,6,-3]]):
    for b in [-1,0,1]:
        x={}
        for s,m,t in zip('00002 00011 00020 00030 00122 00131 11111'.split(),[30,Q(40,3),30,Q(10,3),30,Q(10,3),Q(205,3)],d):
            orb=set(permutations(map(int,s[:4])))
            for u in orb:x[u+(int(s[4]),)]=(m+b*Q(t,12))/len(orb)
        validate(v,x)
        assert sum(w*6*fee(sum(u)) for u,w in x.items())==1000-b*[10,30,30][j]
        for i,t in product(I,[2,3,4]):
            h={(2,2):0,(3,2):1,(2,3):2}.get((v[i],t))
            assert sum((1 if sum(u)==5 else -1)*w for u,w in x.items() if u[i]==t)==(Q(b,v.count(v[i])) if h==j else 0)
print("PASS | 36 profiles | 144 exact primal-dual pairs | 10504 type inequalities | 3 two-sided perturbations")
