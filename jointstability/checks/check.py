from integration import cost, Q
from itertools import product, combinations
from math import prod
from decimal import Decimal as D, getcontext
getcontext().prec=50
def real(x):return D(x.numerator)/x.denominator
tau=2-D(2).sqrt()
m=tau/3
for k in (1,2,3,4):
    edges=[(Q(i,12),Q(i+6,12)) for i in range(1,k+1)]
    p=[Q(i,10) for i in range(1,k+1)]
    W=sum(real(x)*(abs(real(a)-(1-tau)/2)+abs(real(b)-(1+tau)/2))**2 for x,(a,b) in zip(p,edges))
    q=real(sum(x*y for x,y in combinations(p,2)))
    J=real(sum(prod(x if f else 1-x for x,f in zip(p,s))*cost(tuple(e for e,f in zip(edges,s) if f)) for s in product((0,1),repeat=k)))
    loss=J-real(1-sum(p))/3-m*real(sum(p))
    assert W/120+q/90<=loss<=W+q/3
    print(k,'loss',round(loss,10))
