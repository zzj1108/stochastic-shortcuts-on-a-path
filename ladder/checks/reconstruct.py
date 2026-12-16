"""Reconstruct the 50 affine partitions, compare their Lean source byte-for-byte.

This search is outside the trusted proof. The kernel checks each proposed
form and every boundary. It does not need this script.
"""
from pathlib import Path
import itertools
from functools import lru_cache

# forms (k,i,j,constant)
class F(tuple):
 def __new__(cls,*a):return super().__new__(cls,a)
 def __add__(s,t):
    if isinstance(t,int):return F(s[0],s[1],s[2],s[3]+t)
    return F(*(a+b for a,b in zip(s,t)))
 def __neg__(s):return F(*(-a for a in s))
 def __sub__(s,t):return s+ -t
 def __mul__(s,m):return F(*(m*a for a in s))
 def sub(s,d,v):
    a=list(s);a[d]=0
    return F(*a)+v*s[d]
K=F(1,0,0,0);I=F(0,1,0,0);J=F(0,0,1,0);Z=F(0,0,0,0);N=K*8+2
def cut(a,i):
 if a[i]<0:a=-a
 m=a[i]
 assert all(a[z]%m==0 for z in range(3) if z!=i),(a,i)
 return F(*[0 if z==i else -(a[z]//m) for z in range(4)]) 
class Split(Exception):pass
class Slice(Exception):pass
def cells(k,es):
 # The parameter ranges from k to infinity. A row has lo <= i < hi,
 # with l <= j < r in one cell. Eliminate j, then i, then the parameter
 # by checking the extremal endpoint for the sign of each slope.

 def nok(x):
    return x[0]<=0 and x[0]*k+x[3]<=0
 def row(lo,hi):
    def neg(x):return nok(x.sub(1,hi-1 if x[1]>0 else lo))
    def cross(x):
        # x<=0 or x>=0
        if neg(x) or neg(-x):return
        if not x[1]:raise ValueError((k,lo,hi,x))
        t=cut(x,1)
        for b in [t,t-1,t+1]:
            if nok(lo-b) and nok(b-hi) and neg_min(x,lo,b) and neg_min(x,b,hi):raise Slice(b)
        raise ValueError(('no slice',k,lo,hi,x,t))
    def neg_min(x,l,r):
        return any(nok(a.sub(1,r-1 if a[1]>0 else l)) for a in [x,-x])
    def solve(l,r):
        def ok(x):return neg(x.sub(2,r-1 if x[2]>0 else l))
        def win(a,b):return ok(a-b)
        def choice(a,b,c):
            if win(a,b) and win(a,c):return a
            if win(b,a) and win(b,c):return b
            if win(c,a) and win(c,b):return c
            for p,q in [(a,b),(a,c),(b,c)]:
                if not win(p,q) and not win(q,p):raise Split(p-q)
            raise RuntimeError()
        @lru_cache(None)
        def ev(e,x,y):
            if not e:
                if win(x,y):return y-x
                if win(y,x):return x-y
                raise Split(x-y)
            (a,b),*_=e;u=e[1:]
            return choice(ev(u,x,y),ev(u,x,a)+1+ev(u,b,y),ev(u,x,b)+1+ev(u,a,y))
        # A comparison of overlapping affine expressions triggers a split.
        # If the new column cut crosses an old one, restart on shorter rows.
        try:return [(r,ev(es,I,J))]
        except Split as q:
            x=q.args[0]
            if not x[2]:
                cross(x)
                raise ValueError(('why',l,r,x))
            t=cut(x,2)
            for b in [t,t-1,t+1]:
                if neg(l-b) and neg(b-r) and all(any(neg(a.sub(2,v-1 if a[2]>0 else u)) for a in [x,-x]) for u,v in [(l,b),(b,r)]):
                    return solve(l,b)+solve(b,r)
            cross(t-l);cross(t-r)
            raise ValueError(('no cut',lo,hi,l,r,x,t))
    try:return [(hi,solve(I,N))]
    except Slice as e:
        t=e.args[0];return row(lo,t)+row(t,hi)
 return row(Z,N)
def lay(a=0,b=0,c=0,d=0):
    return ((K+a,K*5+b),(K+a,K*7+1+c),(K*3+d,K*7+1+c))
templates=[lay(),lay(d=1),lay(a=-1),lay(a=1),lay(d=2)]
def networks():
    return list(dict.fromkeys(t for e in templates for l in range(1,4) for t in itertools.combinations(e,l)))
def shape(h=20):
 global N
 f=K
 k=f*(2*h)
 def lay(a=0,d=0):
    return ((k+f*(2*a),k*5),(k+f*(2*a),k*7+1),(k*3+f*(2*d),k*7+1))
 N=k*8+2
 return [lay(),lay(a=1),lay(d=1),lay(a=-1)]
def nets(sh):
 return list(dict.fromkeys(t for e in sh for l in range(1,4) for t in itertools.combinations(e,l)))
def total(bs,k):
 def u(p,i=0):return p[0]*k+p[1]*i+p[3]
 s=0
 lo=0
 for b,w in bs:
    hi=u(b);c=I
    for d,z in w:
        a0=u(d)-u(c);b0=d[1]-c[1];c0=2*u(z)+z[2]*(u(c)+u(d)-1);d0=2*z[1]+z[2]*(c[1]+d[1])
        def F(n):return 6*a0*c0*n+3*(b0*c0+a0*d0)*n*(n-1)+b0*d0*n*(n-1)*(2*n-1)
        s+=F(hi)-F(lo)
        c=d
    lo=hi
 return s//12
def P(*xs):return '⟨'+','.join(map(str,xs))+'⟩'
def L(x):return P(x[0],x[3])
def C(x):return P(x[0],x[1],x[3])
def scan(es):
 try:return (2,cells(2,es))
 except ValueError:return (3,cells(3,es))
def decl(es):
 return '['+','.join('('+L(a)+','+L(b)+')' for a,b in es)+']'
def atlas(bs):
 return '[\n'+',\n'.join('  ('+L(b)+',['+','.join('('+C(d)+','+P(*z)+')' for d,z in w)+'])' for b,w in bs)+']'
def audit(i,es,wide):
    m,bs=scan(es)
    n=f'{i:02}'
    tag="atlasEnd far" if wide else "atlasOK"
    out=f"""import Check
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 60000
namespace Ladder
def f{n} : Family := {decl(es)}
def a{n} : Atlas := {atlas(bs)}
theorem cert{n} : {tag} {m} f{n} start a{n}=true := by decide +kernel
"""
    for k in range(3,7):
        out+=f"theorem val{n}_{k} : total {k} start a{n}={12*total(bs,k)} := by decide +kernel\n"
    out+="end Ladder\n"
    file=Path(__file__).resolve().parents[1]/("Chart"+n+".lean")
    if file.read_text(encoding='utf-8')!=out:
        raise ValueError("reconstruction differs from "+file.name)
    return sum(len(w) for _,w in bs)

if __name__=="__main__":
    small=sum(audit(i,e,False) for i,e in enumerate(networks()))
    wide=sum(audit(i,e,True) for i,e in enumerate(nets(shape()),27))
    print(f"All 50 charts reproduced. {small} + {wide} = {small+wide} cells.")
