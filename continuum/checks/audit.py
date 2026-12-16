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
def state(n, active):
    finite = sum(map(sum,rows(n,active,1)))
    r = rows(n+1,active,0)  # the continuum includes the endpoint 1
    area = sum(cell(r[i][j],r[i][j+1],r[i+1][j],r[i+1][j+1],i==j)
               for i in range(n) for j in range(n))
    if not active:
        assert 3*area==192*n**3 and 3*finite==n**3-n
    assert -192*n**2 <= 192*finite-area <= (1+len(active))*192*n**2
    return finite, area

def average(n, layout, p):
    k = len(layout)
    x,y = 0,0
    for j in range(k+1):
        coeff = p.numerator**j * (p.denominator-p.numerator)**(k-j)
        for s in combinations(layout,j):
            a,b = state(n,s)
            x += a*coeff
            y += b*coeff
    scale = n**3 * p.denominator**k
    f,g = Q(x,scale),Q(y,192*scale)
    assert -Q(1,n)<=f-g<=(1+k*p)/n
    return f,g

def run():
    if not __debug__:
        raise RuntimeError("Assertions required")
    probs = [Q(0),Q(1,5),Q(1,2),Q(4,5),Q(1)]
    print("n k layouts evaluated(n,k,p,layout) minF(1/2) minE_on_grid(1/2) max_abs_error")
    total = 0
    for n,k in [(5,1),(6,2),(7,3),(8,3),(9,3),(8,4)]:
        edges = [(i,j) for i,j in combinations(range(n),2) if j-i>=2]
        layouts = list(combinations(edges,k))
        assert len(layouts)==comb((n-1)*(n-2)//2,k)
        err = Q(0)
        for p in probs:
            data = [average(n,t,p) for t in layouts]
            err = max(err,max(abs(f-g) for f,g in data))
            if p==Q(1,2):
                a,b = map(min,zip(*data))
            total += len(data)
        print(n,k,len(layouts),len(probs)*len(layouts),a,b,err)
    print("Total layout-probability pairs:",total)
    print("Paper VIII, p=1/2  n  F(A)-F(B)  E(draw A)-E(draw B)  p/n")
    for t in [2,3,4,6,12,21]:
        n,p = 8*t+2,Q(1,2)
        A = ((t,5*t),(t,7*t+1),(3*t,7*t+1))
        B = A[:2]+((3*t+1,7*t+1),)
        f,g = average(n,A,p)
        h,l = average(n,B,p)
        assert abs(f-h)<=p/n and abs(g-l)<=p/n
        # Substitute odds 1 in the exact formula from Paper VIII.
        assert f-h==Q(-3*t*t-5*t+2,8*n**3)
        print(n,f-h,g-l,p/n)
    print("All independent checks passed.")
if __name__=="__main__":
    run()
