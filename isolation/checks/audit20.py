"""Independent checks in rational arithmetic. Run with python3 -B; no packages needed."""
from pathlib import Path
import ast
from fractions import Fraction as Q
from itertools import combinations
from collections import deque
from math import comb
import sys,re
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT.parent/'stability'/'checks'))
from integration import energy

# Exact polynomials in a,b,c,d,p,r, stored as exponent tuples.
zero=(0,)*6
class Poly(dict):
    def __add__(f,g):
        h=Poly(f)
        for k,v in const(g).items(): h[k]=h.get(k,0)+v
        return Poly((k,v) for k,v in h.items() if v)
    __radd__=__add__
    def __neg__(f): return Poly((k,-v) for k,v in f.items())
    def __sub__(f,g):return f+(-g)
    def __rsub__(f,g):return -f+g
    def __mul__(f,g):
        h=Poly()
        for k,v in f.items():
            for l,u in const(g).items():
                key=tuple(i+j for i,j in zip(k,l))
                h[key]=h.get(key,0)+v*u
        return h+0
    __rmul__=__mul__
    def __truediv__(f,g):return f*(Q(1)/g)
    def __pow__(f,i):
        assert type(i) is int and 0<=i<=6
        h=const(1)
        for _ in range(i):h=h*f
        return h
    def at(f,values):
        out=0
        for k,v in f.items():
            t=v
            for i,x in zip(k,values):
                if i:t=t*x**i
            out+=t
        return out
def const(x):return x if isinstance(x,Poly) else Poly({zero:Q(x)})
V=[Poly({tuple(int(i==j) for j in range(6)):Q(1)}) for i in range(6)]
a,b,c,d,p,r=V
def expr(t):
    if isinstance(t,ast.Constant) and type(t.value) is int:return t.value
    if isinstance(t,ast.Name):return V['abcdpr'.index(t.id)]
    if isinstance(t,ast.UnaryOp) and isinstance(t.op,ast.USub):return -expr(t.operand)
    if isinstance(t,ast.BinOp):
        x,y=expr(t.left),expr(t.right)
        return {ast.Add:lambda:x+y, ast.Sub:lambda:x-y, ast.Mult:lambda:x*y,
                ast.Div:lambda:x/Q(y),ast.Pow:lambda:x**y}[type(t.op)]()
    raise ValueError(t)
def part(a,b):
    x=b-a
    return x*(a+b-1)**2/2-x*(1-x)/2-x**3/12
def q(a,b,c,d,p):
    u=b-a
    t=(12*a*(2-c-d)+3*c*c+6*c*d-9*d*d+(12+3*u)*(d-c)+9*u*u-6*u)/12
    S=part(a,c)+part(a,d)+part(b,d)
    T=2*(part(a,c)+part(c,d))+u*t+part(a,b)+part(b,d)
    U=part(a,b)+part(b,c)+part(c,d)
    return (1-p)**2*S+p*(1-p)*T+p**2*U
def exact_controls():
    text=(ROOT/'Shift20.lean').read_text()
    ctr=[Q(i,10**6) for i in [174771,281289,681191,832689]]+[Q(1,4),Q(0)]
    rad=[Q(61,4000)]*4+[Q(1,100),Q(0)]
    output=0
    for k in range(4):
        line=re.search(r'def rate'+str(k)+r' .*:= (.*)',text)[1]
        f=expr(ast.parse(line.replace('^','**'),mode='eval').body)
        output+=comb(3,k)*r**k*(1-r)**(3-k)*f
        z=f.at([x+y for x,y in zip(ctr,V)])
        assert all(m[5]==0 and sum(m)<=3 for m in z)
        lo=2*z[zero]-Poly((m,abs(v)) for m,v in z.items()).at(rad)
        assert lo>Q(1,400)
        print('Control',k,'terms',len(z),'lower bound',lo,'approx',format(float(lo),'.10f'))
    offset=(r-p)/64
    lhs=q(a,b,c,d,p)+q(a,b,c,d,r)-q(a,b-offset,c,d,p)-q(a,b+offset,c,d,r)
    assert not lhs-output*(r-p)**2
    print('Opposed displacement identity matches in all',len(lhs),'nonzero monomials.')
    # Re-evaluate the unexpanded formula against independent polygon clipping.
    count=0
    for i in [-1,0,1]:
        v=[ctr[k]+Q(i*(-1)**k,100) for k in range(4)]
        for u in [Q(1,1000),Q(6,25),Q(1,4),Q(13,50),Q(4,5),Q(1)]:
            aa,bb,cc,dd=v
            # Check the unshifted chamber and both feasible shifted chambers.
            for adj in [0,(u-Q(1,4))/64,(Q(1,4)-u)/64]:
                j=bb+adj
                if j-aa>min(dd-cc,cc-j):continue
                E=energy(((aa,cc),(aa,dd),(j,dd)),u)
                assert E==Q(1,3)+u*q(aa,j,cc,dd,u)
                count+=1
    print('Direct polygon checks',count)
def ordered(n,extra):
    g=[[] for _ in range(n)]
    for i,j in list(zip(range(n-1),range(1,n)))+list(extra):
        g[i].append(j);g[j].append(i)
    total=0
    for i in range(n):
        ds=[-1]*n;ds[i]=0;queue=deque([i])
        while queue:
            j=queue.popleft()
            for v in g[j]:
                if ds[v]==-1:ds[v]=ds[j]+1;queue.append(v)
        total+=sum(ds)
    return total
def profile(n,edge):
    return [sum(ordered(n,extra) for extra in combinations(edge,k)) for k in (1,2,3)]
def path_samples():
    # Pair comparisons only. Global optimality in these cases is a separate result.
    for n,i,j,k,l,P in [(18,2,6,10,15,[Q(3,5),Q(3,4),Q(7,8)]),
                        (26,3,9,15,22,[Q(3,5),Q(3,4),Q(12,13)]),
                        (40,5,14,23,34,[Q(9,11),Q(33,40),Q(5,6)])]:
        u,v=[profile(n,[(i,k),(i,l),(j+h,l)]) for h in (0,1)]
        x,y,z=[a-b for a,b in zip(u,v)]
        M=y-x-z
        D=y*y-4*x*z
        f=lambda t:x+(y-2*x)*t-M*t*t
        l,m,r=P
        assert f(l)<=0<f(m) and f(r)<=0 and M>0
        assert 1<=D<=M*M*(r-l)**2
        assert f(m)<=M*(m-l)*(r-m) and min(f(l),f(r))>=-M*(r-l)**2
        print('BFS',n,'integer profile difference',x,y,z,'curvature',M,'discriminant',D)
if __name__=='__main__':
    exact_controls()
    path_samples()
    print('All independent checks passed.')
