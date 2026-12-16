"""Independent exact area calculation on a path with rational, zero-cost chords."""
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import isqrt

def val(form,point):
    a,b,c=form
    x,y=point
    return a*x+b*y+c

def clip(poly,form):
    """Intersect the polygon with form(x,y) <= 0."""
    out=[]
    for P,R in zip(poly,poly[1:]+poly[:1]):
        a,b=val(form,P),val(form,R)
        if a<=0:
            out.append(P)
        if a*b<0:
            t=Q(a,a-b)
            out.append(tuple(x+t*(y-x) for x,y in zip(P,R)))
    return out

def lower_integral(poly,forms):
    """Integrate the lower envelope by clipping to the region of each plane."""
    forms=set(forms)
    acc=Q(0)
    for form in forms:
        region=poly
        for other in forms:
            if other!=form:
                region=clip(region,tuple(a-b for a,b in zip(form,other)))
            if len(region)<3:
                break
        if len(region)<3:
            continue
        P=region[0]
        for R,S in zip(region[1:],region[2:]):
            twice=abs((R[0]-P[0])*(S[1]-P[1])-(R[1]-P[1])*(S[0]-P[0]))
            acc+=Q(twice*(val(form,P)+val(form,R)+val(form,S)),6)
    return acc

@cache
def cost(edges):
    X=sorted({Q(0),Q(1)}|{Q(x) for e in edges for x in e})
    assert X[0]==0 and X[-1]==1
    D=[[abs(x-y) for y in X] for x in X]
    for x,y in edges:
        i,j=X.index(x),X.index(y)
        D[i][j]=D[j][i]=Q(0)
    for k,i,j in product(range(len(X)),repeat=3):
        D[i][j]=min(D[i][j],D[i][k]+D[k][j])
    total=Q(0)
    for i,j in product(range(len(X)-1),repeat=2):
        a,b=X[i:i+2]
        c,d=X[j:j+2]
        rect=[(a,c),(b,c),(b,d),(a,d)]
        planes=[(s,t,D[i+u][j+v]-s*X[i+u]-t*X[j+v])
            for u,s in [(0,1),(1,-1)] for v,t in [(0,1),(1,-1)]]
        if i!=j:
            total+=lower_integral(rect,planes)
        else:
            for s in [1,-1]:
                total+=lower_integral(clip(rect,(-s,s,0)),planes+[(s,-s,0)])
    return total

def energy(layout,p):
    return sum(p**j*(1-p)**(3-j)*sum(cost(S) for S in combinations(layout,j))
               for j in range(4))

def pair_main(e,f):
    x,y=map(abs,((e[1]-e[0])-(f[1]-f[0]),sum(e)-sum(f)))
    return (tau-Q(1,2))*x+(1-Q(3,2)*tau)*(y+min(x,y))

N=10**24
root=Q(isqrt(2*N*N),N)
tau=2-root
A=(1-tau)/2
B=1-A
V=(11*root-12)/7
W=(148-103*root)/7
anchor=(A,B)

def audit():
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    assert cost(())==Q(1,3)
    for pairs,expected in [([(0,5),(0,6),(3,5)],(69392,56272,14144)),
                           ([(0,3),(0,7),(3,7)],(71584,48720,16240))]:
        u=[(Q(i,8),Q(j,8)) for i,j in pairs]
        assert tuple(98304*sum(cost(S) for S in combinations(u,k)) for k in [1,2,3])==expected
    # One endpoint shifted, translates, nested pairs, and asymmetric gaps.
    tested=0
    for j in [3,4,5,6]:
        s=Q(1,10**j)
        for x,y in product(range(-3,4),repeat=2):
            f=A+x*s,B+y*s
            true=(cost((anchor,))+cost((f,)))/2-cost((anchor,f))
            assert abs(true-pair_main(anchor,f))<=320*(3*s)**2
            tested+=1
    print("Pair checks:",tested)
    print("p   fan   mirror   nested   translated   mixed")
    for j in range(1,9):
        p=Q(1,10**j)
        h=V*p
        base=energy([anchor]*3,p)
        gains=[]
        for seq in [[-1,0,1],[1,0,-1],[0,0,0],None,[0,1,-1]]:
            d=[-1,0,1] if seq is not None else [0,0,0]
            z=seq if seq is not None else [-1,0,1]
            layout=[(A+(b-a)*h/2,B+(a+b)*h/2) for a,b in zip(d,z)]
            gains.append((base-energy(layout,p))/p**3)
        assert gains[0]==gains[1]
        assert abs(gains[0]-W)<p
        print('1e-'+str(j),*(f'{float(t):.10f}' for t in gains))
    print("2V and W:",f'{float(2*V):.12f}',f'{float(W):.12f}')
    print("All rational checks passed.")
if __name__=='__main__':
    audit()
