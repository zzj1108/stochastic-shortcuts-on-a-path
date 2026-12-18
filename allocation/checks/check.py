"""Rational tests for the fixed-budget theorem. Python 3.10+."""
from fractions import Fraction as Q
from itertools import product,permutations
from math import prod
from integration import cost
if not __debug__:
    raise RuntimeError('Run without -O')

def states(z):
    a,b,c,d=[Q(i,1000) for i in z]
    e=((a,c),(a,d),(b,d))
    return {k:cost(tuple(edge for edge,flag in zip(e,k) if flag)) for k in product(range(2),repeat=3)}

def F(D,p):
    return sum(v*prod(t if i else 1-t for i,t in zip(k,p)) for k,v in D.items())

tables=[states(s) for s in [(175,281,681,833),(120,390,580,900),(80,240,730,790)]]
n=0
verts=centre=0
for i in range(13):
    for j in range(13-i):
        for k in range(13-i-j):
            x,y,z=p=(Q(i,12),Q(j,12),Q(k,12))
            s=sum(p)
            e=x*y+x*z+y*z
            r=s/3
            P=3*r*r-e
            H=r**3-x*y*z
            assert 0<=H<=4*P/9 and P>=0 and e>=0
            assert (P==0)==(x==y==z)
            assert (e==0)==(sum(t>0 for t in p)<=1)
            verts+=e==0
            centre+=P==0
            for D in tables:
                S,T,U=[sum(v for q,v in D.items() if sum(q)==m) for m in [1,2,3]]
                A=Q(1,3)-2*S/3+T/3
                B=U-T+S-Q(1,3)
                avg=sum(F(D,t) for t in permutations(p))/6
                assert F(D,[r]*3)-avg==A*P+B*H
                assert F(D,p)>=(1-s)/3+s*Q(19526,100000)+e/20
            n+=1
assert n==455
M=Q(59914,100000)+Q(6716,200000)+Q(5507,400000)
assert M<=Q(64649,100000)
assert Q(1,3)-2*M/3+Q(14155,100000)>Q(1,300)
assert Q(5,27)-M/3+4*Q(7674,100000)/9>Q(1,300)
print(n,'rate vectors including zero budget,',verts,'concentrated,',centre,'balanced')
print(3*n,'exact permutation identities on three layouts. Bounds on optimal values are proved in Lean.')
