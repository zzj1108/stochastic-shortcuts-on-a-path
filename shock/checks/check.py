"""Independent shortest-path and reconstruction checks. Python 3.10+, no packages."""
from collections import Counter
from itertools import combinations
from random import Random

def total(V, edges):
    """Run a breadth-first search from every source, without any distance cutoff."""
    n = len(V)
    neighbors = [[] for _ in V]
    for a, b in edges:
        neighbors[a].append(b)
        neighbors[b].append(a)
    result = 0
    for x in V:
        queue = [x]
        distances = [-1] * n
        distances[x] = 0
        for a in queue:
            for b in neighbors[a]:
                if distances[b] < 0:
                    distances[b] = distances[a] + 1
                    queue.append(b)
        assert len(queue) == n
        result += sum(distances)
    return result

def models():
    V=range(5)
    yield 2,V,{(a,b) for a,b in combinations(V,2) if (b-a)%5 in (1,4)}
    V=range(10)
    L=list(combinations(range(5),2))
    yield 3,V,{(a,b) for a,b in combinations(V,2) if not set(L[a])&set(L[b])}
    V=range(50)
    def adj(a,b):
        i,j=divmod(a,5)
        k,l=divmod(b,5)
        if k<5:return i==k and (l-j)%5 in (1,4)
        if i>=5:return i==k and (l-j)%5 in (2,3)
        return (i*k+j-l)%5==0
    yield 7,V,{(a,b) for a,b in combinations(V,2) if adj(a,b)}
def neighborhoods(k,V,E):
    N={x:{y for u,y in E if u==x}|{y for y,v in E if v==x} for x in V}
    assert all(len(N[x])==k for x in V)
    assert all(len(N[x]&N[y])+(y in N[x])==1 for x,y in combinations(V,2))
    return N


def edge(a,b):
    return tuple(sorted((a,b)))

def sets_to_check(k, V, E, N, m):
    if m <= 2:
        return list(combinations(sorted(E), m))
    # Test each vertex as a center, with one matching and one extension per center.
    cases = set()
    def add(F):
        assert len(F) == m and set(F) <= E
        cases.add(tuple(sorted(F)))
    for x in V:
        A = sorted(N[x])[:m]
        B = [min(N[a]-{x}) for a in A]
        add([edge(x,a) for a in A])
        add([edge(a,b) for a,b in zip(A,B)])
        add([edge(x,a) for a in A[:-1]] + [edge(A[0],B[0])])
    rng = Random(50000 + m)
    for _ in range(200):
        add(rng.sample(sorted(E),m))
    return sorted(cases)

def reconstruct(labels, responses, k):
    # Treat labels as opaque. The closed neighborhoods of two low-response
    # partners intersect exactly in the full star at their common endpoint.
    cl = {e:{e} for e in labels}
    for (e,f), value in responses.items():
        assert value in (8*k+2,8*k+4)
        if value == 8*k+2:
            cl[e].add(f)
            cl[f].add(e)
    stars = {frozenset(cl[e] & cl[f]) for e in labels for f in cl[e] if e != f}
    assert all(len(S) == k and all(S <= cl[e] for e in S) for S in stars)
    return stars

def check(k,V,E):
    N = neighborhoods(k,V,E)
    base = total(V,E)
    assert base == len(V)*(2*k*k-k)
    labels = list(sorted(E))
    Random(503).shuffle(labels)
    index = {e:i for i,e in enumerate(labels)}
    responses = {}
    for m in range(k):
        cases = sets_to_check(k,V,E,N,m)
        vals = set()
        outside = set()
        low, high = (4*k+3-m)*m, (4*k+2)*m
        for F in cases:
            delta = total(V,E-set(F))-base
            vals.add(delta)
            b = Counter(x for pair in F for x in pair)
            assert delta == 4*(k+1)*m-sum(d*d for d in b.values())
            independent = sum(set(e).isdisjoint(f) for e,f in combinations(F,2))
            assert delta == low + 2*independent
            d = max(b.values(),default=0)
            assert (delta == low) == (d == m)
            assert (delta == high) == (d <= 1)
            assert all(delta >= low + 2*(t-1)*(m-t) for t in b.values())
            if d != m:
                outside.add(delta)
            if m == 2:
                responses[tuple(index[e] for e in F)] = delta
        assert min(vals) == low and max(vals) == high
        if m >= 3:
            assert min(outside) == low+2*(m-2)
        print(f'k={k} m={m} cases={len(cases)} min={low} max={high} nonstar_min={min(outside,default="-")}')
    if k >= 3:
        assert len(responses) == len(E)*(len(E)-1)//2
        recovered = reconstruct(range(len(E)),responses,k)
        expected = [frozenset(index[e] for e in E if x in e) for x in V]
        assert len(recovered) == len(V) and recovered == set(expected)
        assert {(x,y) for x,y in combinations(V,2) if expected[x] & expected[y]} == E
        print(f'{len(responses)} double failures recovered {len(recovered)} vertices and {len(E)} edges')

if __name__ == '__main__':
    for model in models():
        check(*model)
