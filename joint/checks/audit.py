"""Exact polygon checks and high-precision tests of the second-order coefficients.
Run without -O. Standard library only. These calculations are not used by Lean.
"""
from fractions import Fraction as Q
from itertools import combinations
from decimal import Decimal as D, getcontext
from integration import cost, energy

def tail(t):
    return t*t-2*t**3/3

def gap(t):
    return t*t/2-t**3/4

def change(a,b):
    return tail(a)+tail(1-b)+gap(b-a)-type(a)(1)/3

def reduced(p,s):
    a,x,y,z=s
    q=1-p
    return (change(a,x)+q*change(a,y)+q*q*change(a,z)
            +p*change(x,y)+p*q*change(x,z)+p*change(y,z))

def grid():
    count=0
    for s in combinations([Q(i,8) for i in range(9)],4):
        a,x,y,z=s
        chords=[(a,x),(a,y),(a,z)]
        assert cost(tuple(chords))==tail(a)+gap(x-a)+gap(y-x)+gap(z-y)+tail(1-z)
        for p in (Q(1,17),Q(3,8),Q(1)):
            assert energy(chords,p)==Q(1,3)+p*reduced(p,s)
            count+=1
    print('Rational tests:',count)

def shift(s,i,h):
    v=list(s)
    v[i]+=h
    return v

def gradient(p,s):
    # Central differences at two scales cancel the cubic term identically.
    def column(i,h):
        return (reduced(p,shift(s,i,h))-reduced(p,shift(s,i,-h)))/(2*h)
    h=D(1)/16
    return [(4*column(i,h)-column(i,2*h))/3 for i in range(4)]

def hessian(p,s):
    # The Hessian of a cubic polynomial is affine.
    h=D(1)/16
    cols=[]
    for i in range(4):
        a=gradient(p,shift(s,i,h))
        b=gradient(p,shift(s,i,-h))
        cols.append([(x-y)/(2*h) for x,y in zip(a,b)])
    return [list(row) for row in zip(*cols)]

def solve(H,g):
    aug=[row+[d] for row,d in zip(H,g)]
    for j in range(4):
        k=max(range(j,4),key=lambda i:abs(aug[i][j]))
        aug[j],aug[k]=aug[k],aug[j]
        c=aug[j][j]
        aug[j]=[x/c for x in aug[j]]
        for i in range(4):
            if i!=j:
                r=aug[i][j]
                aug[i]=[x-r*y for x,y in zip(aug[i],aug[j])]
    return [row[-1] for row in aug]

def run():
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    grid()
    getcontext().prec=155
    t=D(2).sqrt()
    A=(t-1)/2
    B=1-A
    V=(11*t-12)/7
    coeff=[(1732-1261*t)/294,(8787*t-11920)/2058,(13233*t-18748)/2058,(3957*t-8896)/2058]
    print('p             a               x               y               z          max error')
    for j in (3,5,8,12,16,20,24):
        p=D(10)**(-j)
        base=[A,B-V*p,B,B+V*p]
        s=base
        for step in range(8):
            g=gradient(p,s)
            if max(map(abs,g))<D('1e-133'):
                break
            delta=solve(hessian(p,s),g)
            s=[x-d for x,d in zip(s,delta)]
        assert max(map(abs,gradient(p,s)))<D('1e-130')
        a,x,y,z=s
        assert D('0.2')<a<D('0.25') and D('0.75')<x<y<z<D('0.80')
        assert z-y<y-x
        c=[(x-b)/p**2 for x,b in zip(s,base)]
        error=max(abs(x-y) for x,y in zip(c,coeff))
        assert error<20*p
        print(f'1e-{j:<3}',*(f'{x:15.11f}' for x in c),f'{error:.4E}')
    print('limit ',*(f'{x:15.11f}' for x in coeff))
    print('gap coefficient:',f'{coeff[1]+coeff[3]-2*coeff[2]:.12f}')
    print('All checks passed.')

if __name__=='__main__':
    run()
