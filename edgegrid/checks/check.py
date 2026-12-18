"""Validate grid recovery from visible edges only, for every oriented root edge."""
from itertools import combinations, product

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


def make_grid(V, N, x, y):
    """Grid coordinates are computed once, before erasure."""
    A, B = N[x]-{y}, N[y]-{x}
    coords = {}
    for a,b in product(A,B):
        z, = N[a] & N[b]
        assert z not in coords
        coords[z] = a,b
    assert set(coords) == set(V)-N[x]-N[y]
    grid = {s:{coords[q] for q in N[p] if q in coords} for p,s in coords.items()}
    for (a,b),nb in grid.items():
        assert len(nb) == len(A)-1
        assert {j for j,t in nb} == A-{a}
        assert {t for j,t in nb} == B-{b}
    return A,B,grid


def vector(A, B, r, p, visible):
    """Binary vector restricted to visible targets off the source axes."""
    a,b = p
    nb = visible[p]
    reached = nb.union(*(visible[z] for z in nb))
    return {(j,t):(j,t) in reached for j,t in product(A-{a,r}, B-{b})}


def decode_star(A, B, r, p, bits):
    """The decoder receives no edges or lists of direct neighbors."""
    a,b = p
    assert set(bits) == set(product(A-{a,r},B-{b}))
    misses = {z for z,ok in bits.items() if not ok}
    assert len(misses) == len(A)-2
    assert {j for j,t in misses} == A-{a,r}
    d, = B-{b}-{t for j,t in misses}
    return (r,d), misses | {p}


def check(k,V,E):
    N = neighborhoods(k,V,E)
    tests = queries = rows = 0
    for x in V:
        for y in sorted(N[x]):
            A,B,grid = make_grid(V,N,x,y)
            assert len(A) == len(B) == k-1
            for r in sorted(A):
                visible = {p:{q for q in nb if q[0] != r}
                           for p,nb in grid.items() if p[0] != r}
                assert set(visible) == set(product(A-{r}, B))
                tests += 1
                for a in A-{r}:
                    recovered = {}
                    for b in B:
                        p = a,b
                        bits = vector(A,B,r,p,visible)
                        q,star = decode_star(A,B,r,p,bits)
                        assert q not in recovered
                        recovered[q] = star
                        # Separate one-step baseline, used only for comparison.
                        col, = B-{b}-{t for j,t in visible[p]}
                        assert q == (r,col)
                        assert grid[p]-visible[p] == {q}
                        queries += 1
                    assert recovered == {q:nb for q,nb in grid.items() if q[0] == r}
                    rows += 1
    assert tests == 2*len(E)*(k-1)
    assert queries == tests*(k-1)*(k-2)
    print(f'k={k} oriented_edges={2*len(E)} erasures={tests} '
          f'source_rows={rows} vectors={queries} bits={queries*(k-2)*(k-3)}')


if __name__ == '__main__':
    for args in models():
        check(*args)
