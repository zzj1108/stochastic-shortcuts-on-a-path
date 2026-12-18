from fractions import Fraction as Q
from itertools import product
from integration import cost
from math import prod
def mix(a,b,c,f,x,y):
    return (1-x)*(1-y)*a+x*(1-y)*b+y*(1-x)*c+x*y*f
u=[(Q(1,5),Q(4,5)),(Q(1,4),Q(3,4)),(Q(3,10),Q(9,10))]
def cond(t,z):
    return (1-z)*cost(t)+z*cost(t+(u[2],))
N=0
for z in [0,Q(1,20),Q(1,10)]:
    a,b,c,f=[cond(t,z) for t in [(),(u[0],),(u[1],),tuple(u[:2])]]
    lo=(1-z)*Q(14155,100000)+z*Q(7674,100000)
    assert (1-z)*Q(1,3)+z*Q(19526,100000)+2*lo>=Q(589,1000)
    for i,j,k in product(range(1,13),repeat=3):
        if k>j or j>i or i+j>12:continue
        x,y,d=map(lambda q:Q(q,12),(i,j,k))
        R=x-y+d
        t=mix(a,b,c,f,x,y)
        g=t-mix(a,b,c,f,x+d,y-d)
        assert g==d*R*(a+f-2*b)+d*(1-R)*(c-b)
        rev=t-mix(a,b,c,f,y-d,x+d)
        assert rev==d*R*(a+f-2*c)+(d*(1-R)+x-y)*(b-c)
        if t<=mix(a,*[Q(196,1000)]*3,x,y):
            assert max(g,rev)>=d*R/1000
            N+=1
print("Admissible comparisons:",N)
assert N>0
