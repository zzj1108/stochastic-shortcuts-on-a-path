"""Independent rational integration of each open state. Python 3.10+, no dependencies."""
from fractions import Fraction as Q
from itertools import product

def pairs(poly):
    return zip(poly, poly[1:] + poly[:1])

def at(f, p):
    return f[0]*p[0] + f[1]*p[1] + f[2]

def clip(poly, f):
    # Sutherland-Hodgman clipping by f <= 0
    out = []
    for p, q in pairs(poly):
        v, w = at(f, p), at(f, q)
        if v <= 0:
            out.append(p)
        if v*w < 0:
            out.append(tuple(a + (b-a)*v/(v-w) for a,b in zip(p,q)))
    return out

def integrate(poly, f):
    # Signed triangles with apex at (0,0), using the affine centroid rule
    return sum((p[0]*q[1]-p[1]*q[0])*(f[2]+at(f,p)+at(f,q))/6 for p,q in pairs(poly))

def state(edges):
    pts = sorted({Q(0), Q(1)} | {t for edge in edges for t in edge})
    dist = {(i,j):abs(i-j) for i,j in product(pts, repeat=2)}
    for i,j in edges:
        dist[i,j] = dist[j,i] = Q(0)
    for k,i,j in product(pts, repeat=3):
        dist[i,j] = min(dist[i,j], dist[i,k]+dist[k,j])
    cells = list(zip(pts, pts[1:]))
    area = total = Q(0)
    for (a,b),(c,d) in product(cells, repeat=2):
        if a >= d:
            continue
        base = clip([(a,c),(b,c),(b,d),(a,d)], (1,-1,0))
        # Direct route y-x, or via the first and last visited sites
        forms = {(-1,1):Q(0)}
        for i,j in product(pts, repeat=2):
            s, t = 1 if a >= i else -1, 1 if c >= j else -1
            h = dist[i,j]-s*i-t*j
            forms[s,t] = min(h, forms.get((s,t), h))
        for (s,t),h in forms.items():
            poly = base
            for (u,v),k in forms.items():
                poly = clip(poly, (s-u,t-v,h-k))
            area += integrate(poly, (0,0,1))
            total += integrate(poly, (s,t,h))
    assert area == Q(1,2)
    return 2*total

def run(name, edges):
    print(name)
    vals = [state([e for i,e in enumerate(edges) if mask & (1<<i)]) for mask in range(8)]
    assert vals[0] == Q(1,3)
    for m,v in enumerate(vals):
        print(f'  {m:03b}  {v}')
    costs = [sum(v for i,v in enumerate(vals) if i.bit_count()==j) for j in [1,2,3]]
    print('  S, T, U =', ', '.join(map(str, costs)))
    print('  decimals ', '  '.join(f'{float(x):.10f}' for x in costs))
    return costs

if __name__ == '__main__':
    for name, coords, denom, bounds in [
        ('sample23', [15,35,62,85], 100, [62030,46290,11350]),
        ('last15', [174771,281289,681191,832689], 10**6, [59914,49181,13181])]:
        a,b,c,d = (Q(x,denom) for x in coords)
        costs = run(name, [(a,c),(a,d),(b,d)])
        assert all(x<=Q(k,10**5) for x,k in zip(costs,bounds))
    print('All states integrated exactly and all six bounds verified.')
