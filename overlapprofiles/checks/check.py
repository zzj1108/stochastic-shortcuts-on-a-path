from itertools import combinations, product
from collections import Counter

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



def independent_sets(V, N, size):
    excluded = {v:sum(1<<x for x in N[v]) for v in V}
    def recurse(available, left, chosen):
        if left == 0:
            yield frozenset(chosen)
            return
        while available.bit_count() >= left:
            b = available & -available
            available ^= b
            x = b.bit_length()-1
            yield from recurse(available & ~excluded[x], left-1, chosen+[x])
    yield from recurse(sum(1<<x for x in V), size, [])

def inspect(V, N, k, t, S, T, choices):
    a = len(T - S)
    assert a >= k
    W = set(V) - S - T
    d = {x:len(N[x] & (T - S)) for x in W}
    assert all(d[x] == len(N[x] & (S - T)) for x in W)
    assert sum(d.values()) == (k-t)*a
    assert sum(x*x for x in d.values()) == a*(a-t)
    other = 2*(k-t) + 2
    assert sum((x-1)*(x-2) for x in d.values()) == (a-k)*(a-other)
    assert a == k or a >= other
    if a == other:
        assert all(x in (1, 2) for x in d.values())
    assert {R for R in choices if R <= S|T} == {S, T}
    remaining = set(S ^ T)
    queue = [remaining.pop()]
    while queue:
        u = queue.pop()
        neighbors = N[u] & remaining
        queue.extend(neighbors)
        remaining.difference_update(neighbors)
    assert not remaining


def parameters():
    allowed = []
    for a in range(57, 401):
        n = 2850-a
        first = 49*a
        second = a*(a-8)
        slack = second-3*first+2*n
        assert slack == (a-57)*(a-100)
        if slack >= 0:
            allowed.append(a)
    assert allowed == [57] + list(range(100, 401))
    print("gap test: all exchange sizes 58 through 99 excluded")

    # Quotient for the hypothetical intersection of size 300, in the order I,U,C,W1,W2.
    m = 100
    n2 = 49*m - (2850-m)
    sizes = [300, 100, 100, 2850-m-n2, n2]
    assert sizes == [300, 100, 100, 600, 2150]
    rows = []
    for i, initial in enumerate([[0,0,0], [0,0,8], [0,8,0], [7,1,1], [6,2,2]]):
        outer = 57-sum(initial)
        w2 = m + 56*(i == 2) - initial[2] - 8*initial[1] - outer
        rows.append(initial + [outer-w2, w2])
    assert all(min(row) >= 0 and sum(row) == 57 for row in rows)
    for i, j in product(range(5), repeat=2):
        assert sizes[i]*rows[i][j] == sizes[j]*rows[j][i]
        # The degree-57 adjacency identity pushed down to the five classes.
        value = rows[i][j] + sum(rows[i][k]*rows[k][j] for k in range(5))
        assert value == sizes[j] + 56*(i == j)
    print("overlap 300: cell sizes", sizes)
    print("quotient", rows)
    assert all(b*b*a*(a-8) + a*a*b*(b-8) - 2*a*b*a*(b-8) == -8*a*b*(b-a) < 0
               for b in allowed for a in allowed if a < b)
    print("all strictly nested surviving sizes give negative sums of squares")


if __name__ == "__main__":
    parameters()
    for k, V, E in models():
        if k == 2:
            continue
        N = neighborhoods(k, V, E)
        size,t = {3:(4,2), 7:(15,3)}[k]
        choices = set(independent_sets(V,N,size))
        assert len(choices) == {3:5,7:100}[k]
        counts = Counter()
        for S,T in combinations(choices, 2):
            inspect(V,N,k,t,S,T,choices)
            counts[len(S & T)] += 1
        print(f"degree {k}, {len(choices)} cocliques, {sum(counts.values())} pairs, overlaps",
              sorted(counts.items()))
