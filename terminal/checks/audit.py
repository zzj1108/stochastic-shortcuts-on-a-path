"""Independent BFS audit. Standard Python 3.9+, no floating point or Lean imports."""
from collections import deque
from functools import lru_cache
from fractions import Fraction as F
from itertools import combinations
from math import isqrt


@lru_cache(None)
def savings(n, edges):
    graph = [[] for _ in range(n)]
    for u, v in list(edges) + [(i, i+1) for i in range(n-1)]:
        graph[u].append(v)
        graph[v].append(u)
    total = left = right = across = 0
    for i in range(n):
        q = deque([i])
        dist = [-1]*n
        dist[i] = 0
        while q:
            a = q.popleft()
            for b in graph[a]:
                if dist[b] < 0:
                    dist[b] = dist[a]+1
                    q.append(b)
        for j in range(i+1, n):
            d = j-i-dist[j]
            total += d
            if i == 0:
                left += d
            if j == n-1:
                right += d
                if i == 0:
                    across = d
    return total, left, right, across


def profile(n, es):
    es = sorted(es)
    assert len(set(es)) == len(es) == 3
    assert all(0 <= a < b-1 < n-1 for a, b in es)
    return tuple(zip(*(tuple(map(sum, zip(*(savings(n, group) for group in combinations(es, j)))))
                       for j in (1, 2, 3))))


def gap(v, w):
    return v[0]-w[0], w[1]-v[1], v[2]-w[2]


def family():
    base = [(0, 2), (0, 6)]
    last = [(1, 5), (2, 5), (1, 6)]
    rows = [profile(7, base+[e]) for e in last]
    for name, row in zip('VWJ', rows):
        print(name, row)
    for l in range(19):
        r = 4*l+9
        n = 7+l+r
        v, w, j = [profile(n, [(a+l, b+l) for a, b in base+[e]])[0] for e in last]
        for coeffs, target in zip(rows, (v, w, j)):
            assert tuple(a+l*b+r*c+l*r*d for a, b, c, d in zip(*coeffs)) == target
            assert all(a > b for a, b in zip(j, target)) or target == j
        c = 2*l+4
        assert gap(v, w) == (c*c-3, 2*c, 1)
        assert n <= 8*(c-2) and c-2 <= n//2-1
        width = F(c+2, c+3)-F(c-2, c-1)
        assert F(1, (n-1)**2) <= width <= F(49, n*n)
    print("Extended paths checked for L = 0,...,18")


def finite():
    for n, a, b, c, d, target in [(18,2,6,10,15,(24,16,2)),
                                   (26,3,9,15,22,(51,34,3)),
                                   (40,5,14,23,34,(135,57,6))]:
        v, w = [profile(n, [(a,c), (a,d), (b+i,d)])[0] for i in [0,1]]
        assert gap(v, w) == target
        print("Prior comparison", n, v, w, target)
    for n in [18,26,40,100,1000]:
        k = next(i for i in range(n*isqrt(n)+1) if 8*(i*i+3*i+1) > n*(n-1)*(2*n-1))
        print("n, integer cutoff, one-step probability ceiling:", n, k, F(n//2-1,n//2))


def exhaustive(n):
    edges = [(a,b) for a in range(n) for b in range(a+2,n)]
    plans = {es:profile(n,es)[0] for es in combinations(edges,3)}
    profiles = set(plans.values())
    cap = n*(n-1)*(n-2)//6
    M = F(n*(n-1)*(2*n-1),8)
    count = near = 0
    for s,t,u in profiles:
        assert s <= M and s <= t <= 3*u <= 3*cap
    for v in profiles:
        for w in profiles:
            a,b,c = gap(v,w)
            if min(a,b,c) < 1 or b*b <= 4*a*c:
                continue
            count += 1
            # Positive distinct roots. k below the first root iff f(k)>0 and f'(k)<0.
            for k in range(isqrt(a)+1):
                if b <= 2*c*k or a-b*k+c*k*k <= 0:
                    break
                assert k*k+3*k+1 <= a <= M
                assert (k+2)*(k+3)+2 <= 3*cap
    for es,v in plans.items():
        for i,(a,b) in enumerate(es):
            for e in [(a-1,b), (a+1,b), (a,b-1), (a,b+1)]:
                key = tuple(sorted(es[:i]+(e,)+es[i+1:]))
                if key not in plans:
                    continue
                A,B,C = gap(v,plans[key])
                assert 4*A <= (n-1)**2
                if min(A,B,C)>0 and B*B > 4*A*C:
                    near += 1
                    k = n//2-1
                    assert B <= 2*C*k or A-B*k+C*k*k <= 0
                    if B > 2*C and A-B+C >= 0:
                        assert A+B+C <= (n-1)**2
    print("n, layouts, profiles, returning profile pairs, returning neighbor moves:",
          n,len(plans),len(profiles),count,near)


def tables():
    for k in range(1,501):
        H = ((k+1)*(k+2)+2+2)//3
        d = (k*(k+1)+2)//3
        s = 3*d-k*(k+1)
        t = 3*d+2*k+1
        pairs = [(t+i)//3 for i in range(3)]
        assert 0 <= s <= min(pairs) <= max(pairs) < H and d <= H and sum(pairs)==t
        assert gap((3*d,3*d,H),(s,t,H-1)) == (k*(k+1),2*k+1,1)
    print("Abstract constructions checked for k = 1,...,500")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are checked.")
    family()
    finite()
    tables()
    for n in range(4,10):
        exhaustive(n)
    print("All checks passed.")
