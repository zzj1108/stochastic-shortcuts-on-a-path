"""Exact checks of five rational sites and all local order patterns. Python 3.10+."""
from fractions import Fraction as Q
from itertools import product, permutations
from math import prod
from decimal import Decimal as D,localcontext
from integration import cost

if not __debug__:
    raise RuntimeError('Run without -O')
base=Q(1,4)
eps=Q(1,10**8)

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

# Rounded metrical sites from the common-rate calculations in Paper 19.
sites=[
 (240,[176067177375275,277769771679571,684789406862000,831685696597905]),
 (245,[175416928911796,279529312823335,682978405764691,832190695397256]),
 (250,[174770954648044,281288827614924,681191163257852,832688881120909]),
 (255,[174129442402713,283047376251853,679427961572394,833180471253575]),
 (260,[173492569733703,284804020645068,677689065676157,833665675683916])]
count={2:0,4:0,12:0}
orders=list(permutations(range(3)))
for t,row in sites:
    r=Q(t,1000)
    X=tuple(Q(z,10**15) for z in row)
    A=raw(X)
    assert A==poly(X)
    for s in (r-eps,r+eps):
        left=(1-s)*(A[1,0,0]-A[0,0,1])+s*(A[1,1,0]-A[0,1,1])
        right=(1-s)*(A[0,0,1]-A[0,1,0])+s*(A[1,0,1]-A[1,1,0])
        assert left>=Q(8,10**5) and right>=Q(3,1000)
    for v in product([-1,0,1],repeat=3):
        p=tuple(r+eps*j for j in v)
        bills=[F(A,[p[i] for i in perm]) for perm in orders]
        wins=[a for a,f in zip(orders,bills) if f==min(bills)]
        assert wins==[a for a in orders if p[a[0]]<=p[a[2]]<=p[a[1]]]
        count[len(wins)*2]+=1
    print(t,'of 1000, swap gaps at upper endpoint',dec(left),dec(right))
assert count=={2:30,4:90,12:15}
assert 6*eps*192*10**12/Q(24,100)+1350000000<=1400000000
assert 72*eps<Q(24,100)/1000
assert Q(3,200)-12*eps*100**2>=Q(1,75)
print('40 state costs and 135 rate vectors checked, with reflection',count)
print('Fixed rational sites only. Universal results are in TubeMain.lean.')
