"""Independent exact area calculation on a path with rational, zero-cost chords."""
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product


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

