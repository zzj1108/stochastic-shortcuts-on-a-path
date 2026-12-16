"""Independent integer checks. Run with Python 3.10+ and assertions enabled."""
from collections import deque
from functools import cache
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb

def rows(n, edges, toll):
    adj = [[] for _ in range(n)]
    for x, y, w in [(i,i+1,1) for i in range(n-1)]+[(x,y,toll) for x,y in edges]:
        adj[x].append((y,w))
        adj[y].append((x,w))
    d = []
    for s in range(n):
        z = [n+1]*n
        z[s] = 0
        q = deque([s])
        while q:
            x = q.popleft()
            for y,w in adj[x]:
                if z[y]>z[x]+w:
                    z[y] = z[x]+w
                    (q.append if w else q.appendleft)(y)
        d.append(z)
    return d

@cache
def cell(a,b,c,d,same):
    # Costs are affine on the 16 triangles of a unit cell pair. Use coordinates
    # scaled by 4. Each half-square has four triangles meeting at its centre.
    def cost(x,y):
        m = min(x+y+4*a, x+4-y+4*b, 4-x+y+4*c, 8-x-y+4*d)
        return min(m,abs(x-y)) if same else m
    return sum(4*cost(i+1,j+1)+2*sum(cost(i+x,j+y) for x,y in product((0,2),repeat=2))
               for i,j in product((0,2),repeat=2))

@cache
def area(n,active):
    # The returned integer is the continuum mean times 192*n^3.
    r = rows(n+1,active,0)
    return sum(cell(r[i][j],r[i][j+1],r[i+1][j],r[i+1][j+1],i==j)
               for i in range(n) for j in range(n))

def profile(n,u):
    return tuple(sum(area(n,s) for s in combinations(u,k)) for k in (1,2,3))

def numerator(t,r,s):
    x,y,z = t
    return x*(s-r)**2+y*r*(s-r)+z*r**2

def search_example(n,data):
    # Find a pair with the prescribed strict rank switches, condensed by profile.
    best = None
    for f,u in data.items():
        for g,v in data.items():
            if f[0]>=g[0] or f[1]<=g[1] or f[2]>=g[2]:
                continue
            x,y,z = (a-b for a,b in zip(f,g))
            score = min(-(16*x+4*y+z),x+y+z,-(x+4*y+16*z))
            if score>0 and (best is None or score>best[0]):
                best = score,u,v,f,g
    assert best is not None
    return best[1:]

def audit(n):
    from itertools import combinations_with_replacement as multi
    e = [(a,b) for a in range(n+1) for b in range(a,n+1)]
    scale = 192*n**3
    assert 3*area(n,())==scale
    for pair in e:
        a,b=(Q(x,n) for x in pair)
        t=b-a
        assert Q(area(n,(pair,)),scale)==Q(1,3)-t*(1-t)/2-t**3/12+t*(a+b-1)**2/2
    data = {}
    samples = [(1,5),(1,2),(4,5)]
    minima = {p:10**30 for p in samples}
    count = 0
    for u in multi(e,3):
        f = profile(n,u)
        for p in samples:
            minima[p]=min(minima[p],numerator(f,*p))
        count+=1
        if len(set(u))==3 and all(i<j for i,j in u):
            data.setdefault(f,u)
    assert count==comb(len(e)+2,3)
    print("Grid denominator, all single edges, all triples with repetition:",n,len(e),count)
    print("Distinct profiles of triples with three different nonloops:",len(data))
    u,v,f,g = search_example(n,data)
    print("U and W integer endpoints to divide by n:",u,v)
    print("Profile denominator:",scale)
    print("S,T,U numerators:",f,g)
    x,y,z = (a-b for a,b in zip(f,g))
    assert x<0<y and z<0
    print("p, E(U)-E(W), E(U)-grid minimum, E(W)-grid minimum")
    for r,s in samples:
        a,b = numerator(f,r,s),numerator(g,r,s)
        low = minima[(r,s)]
        factor = Q(r,scale*s**3)
        assert ((a>b) if r*2==s else (a<b))
        assert min(a,b)>low
        print(Q(r,s),factor*(a-b),factor*(a-low),factor*(b-low))
    K = y-x-z
    L = sum(abs(i-j) for h,t in zip(u,v) for i,j in zip(h,t))
    assert Q(K,scale) <= 4*Q(L,n)
    print("K and matched motion:",Q(K,scale),Q(L,n))
    print("All checks passed.")
if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    audit(8)
