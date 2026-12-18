from fractions import Fraction as Q
from itertools import combinations, product
from math import prod
from integration import cost
def check(p):
    s=sum(p)
    q=sum(x*y for x,y in combinations(p,2))
    D=s-1+prod(1-x for x in p)
    assert D>=(1-s/3)*q>=Q(2,3)*q
    assert (q==0)==(sum(x>0 for x in p)<=1)
    return D,q
N=0
for k in range(6):
    for l in product(range(7),repeat=k):
        if sum(l)>6:continue
        check(tuple(Q(x,6) for x in l))
        N+=1
print("Exact rate vectors:",N)
p=(Q(1,4),Q(1,5),Q(1,6),Q(1,7))
u=[(Q(i,10),Q(i+5,10)) for i in range(1,5)]
D,q=check(p)
J=0
for v in product((0,1),repeat=len(p)):
    w=prod(x if b else 1-x for b,x in zip(v,p))
    J+=w*cost(tuple(e for e,b in zip(u,v) if b))
assert J>=(1-sum(p))/3+sum(p)*Q(196,1000)+q/45
print("Four-edge example: fee, expected extra openings, guaranteed gap:",J,D,q/45)
