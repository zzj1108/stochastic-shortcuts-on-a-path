"""Independent rational check of the anchor and all order patterns. Python 3.10+."""
from fractions import Fraction as Q
from itertools import product, permutations
from math import prod
from decimal import Decimal as D,localcontext
from integration import cost

if not __debug__:
    raise RuntimeError('Run without -O')
base=Q(1,4)
eps=Q(1,10**11)
site=tuple(Q(z,10**12) for z in [174770954648,281288827615,681191163258,832688881121])

def dec(x):
    with localcontext() as ctx:
        ctx.prec=18
        return f'{D(x.numerator)/D(x.denominator):.15E}'

def raw(X):
    a,b,c,d=X
    edges=((a,c),(a,d),(b,d))
    return {k:cost(tuple(e for e,t in zip(edges,k) if t)) for k in product([0,1],repeat=3)}

def part(a,b):
    s=b-a
    return -s*(1-s)/2-s**3/12+s*(a+b-1)**2/2

def poly(X):
    a,b,c,d=X
    v=b-a
    assert 0<a<b<c<d<1 and v<min(c-b,d-c)
    L=(-12*a*c-12*a*d+24*a+3*c*c+6*c*d-3*c*v-12*c-9*d*d+3*d*v+12*d+9*v*v-6*v)/12
    ab,ac,ad,bc,bd,cd=(part(i,j) for i,j in [(a,b),(a,c),(a,d),(b,c),(b,d),(c,d)])
    return dict(zip(product([0,1],repeat=3),[Q(1,3)+t for t in
                 (0,bd,ad,bd+ab,ac,ac+cd+v*L,ac+cd,ab+bc+cd)]))

def move(X,V,s):
    return tuple(x+s*v for x,v in zip(X,V))

def F(T,p):
    return sum(u*prod(r if b else 1-r for b,r in zip(k,p)) for k,u in T.items())

A=raw(site)
assert A==poly(site)
left=(3*(A[1,0,0]-A[0,0,1])+A[1,1,0]-A[0,1,1])/4
right=(3*(A[0,0,1]-A[0,1,0])+A[1,0,1]-A[1,1,0])/4
print('Reference swap margins',dec(left),dec(right))
assert min(left,right)>Q(3,10000)
assert Q(3,10000)-Q(12,10**6)-2*eps>=Q(1,4000)
ref=F(A,[base]*3)
cap=Q(2499918307,10**10)
assert ref==Q(47998431481583441913928919278961370553,192000000000000000000000000000000000000)
assert cap>ref+6*eps
print('Clearance below cutoff',dec(cap-ref))
assert 36*eps<Q(3,4000)
assert 1728*eps+Q(4,10**12)<Q(1,10**6)
assert Q(1,48)-12*eps*10**6>Q(1,50)
count={2:0,4:0,12:0}
for pattern in product([-1,0,1],repeat=3):
    p=tuple(base+eps*j for j in pattern)
    orders=list(permutations(range(3)))
    bills=[F(A,[p[i] for i in perm]) for perm in orders]
    wins=[a for a,f in zip(orders,bills) if f==min(bills)]
    assert wins==[a for a in orders if p[a[0]]<=p[a[2]]<=p[a[1]]]
    count[len(wins)*2]+=1
assert count=={2:6,4:18,12:3}
print('Labelled minima at the reference on the 27-point probability grid',count)
for V in product([-1,1],repeat=4):
    V=tuple(Q(v,2*10**6) for v in V)
    lo,hi,outerL,outerR=(raw(move(site,V,s)) for s in [-1,1,-1000,1000])
    for k in A:
        assert outerL[k]+outerR[k]-2*A[k]==1000**2*(lo[k]+hi[k]-2*A[k])
print('Checked 16 directions and 128 exact identities by polygon integration.')
print('These are tests at selected sites. The full classification is in ChambersMain.lean.')
