"""Exact independent matrix and partition tests, Python 3.10+, standard library."""
from itertools import combinations, product
from math import lcm


def multiply(X, Y):
    columns = list(zip(*Y))
    return [[sum(a*b for a, b in zip(row, col)) for col in columns] for row in X]


def trace(X):
    return sum(row[i] for i, row in enumerate(X))


def combine(x, X, y, Y):
    return [[x*a+y*b for a, b in zip(r, s)] for r, s in zip(X, Y)]


def identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def petersen():
    V = [set(p) for p in combinations(range(5), 2)]
    return [{j for j, y in enumerate(V) if x.isdisjoint(y)} for x in V]


def hoffman_singleton():
    N = [set() for _ in range(50)]
    for a, b in combinations(range(50), 2):
        i, j = divmod(a, 5)
        t, s = divmod(b, 5)
        if t < 5:
            edge = i == t and (s-j) % 5 in (1, 4)
        elif i >= 5:
            edge = i == t and (s-j) % 5 in (2, 3)
        else:
            edge = (i*t+j-s) % 5 == 0
        if edge:
            N[a].add(b)
            N[b].add(a)
    return N


def check_graph(N, k):
    assert len(N) == k*k + 1
    for i, S in enumerate(N):
        assert i not in S and len(S) == k
        assert all(i in N[j] for j in S)
    assert all(len(N[x] & N[y]) + (y in N[x]) == 1
               for x, y in combinations(range(len(N)), 2))


def partitions(n):
    # Insert vertices in increasing order, starting a cell only at its minimum.
    cells = []

    def extend(v):
        if v == n:
            yield [set(C) for C in cells]
            return
        for C in cells:
            C.add(v)
            yield from extend(v+1)
            C.remove(v)
        cells.append({v})
        yield from extend(v+1)
        cells.pop()
    yield from extend(0)


def quotient(N, cells):
    B = []
    for C in cells:
        counts = [len(N[min(C)] & D) for D in cells]
        for i in C:
            if any(len(N[i] & D) != b for D, b in zip(cells, counts)):
                return None
        B.append(counts)
    return B


def check_partition(N, cells, B, a, b):
    # Restricted eigenvalues are a, -b. Clear denominators in the averaging
    # projector using d so every entry and matrix equality is integral.
    n = len(N)
    assert set.union(*cells) == set(range(n)) and sum(map(len, cells)) == n
    d = lcm(*map(len, cells))
    A = [[int(j in S) for j in range(n)] for S in N]
    E = [[0]*n for _ in range(n)]
    for C in cells:
        for i in C:
            for j in C:
                E[i][j] = d//len(C)
    P = combine(d, identity(n), -1, E)
    T = multiply(A, P)
    assert T == multiply(P, A)
    assert trace(E) == d*len(cells) and trace(T) == -d*trace(B)
    assert all(sum(row) == 0 for row in P)
    gap = a+b
    X = combine(1, T, b, P)
    Y = combine(a, P, -1, T)
    values = []
    for M in (X, Y):
        assert multiply(M, M) == [[gap*d*z for z in row] for row in M]
        q, r = divmod(trace(M), gap*d)
        assert r == 0 and q >= 0
        values.append(q)
    u, v = values
    assert u+v == n-len(cells) and b*v-a*u == trace(B)
    if trace(B) == 0:
        assert (n-len(cells)) % gap == 0
    return u, v


def check_degree57():
    # Products of formal coefficient pairs xP + yT, after cancelling s.
    def mul(U, V):
        x, y = U
        z, w = V
        return (x*z+56*y*w, x*w+y*z-y*w)

    X, Y = (8, 1), (7, -1)
    assert mul(X, X) == (120, 15) and mul(Y, Y) == (105, -15)
    assert mul(X, Y) == (0, 0)
    # Both formulations, independent cells. No graph of order 3250 is assumed.
    survivors = []
    for r in range(1, 3251):
        m7, left = divmod(8*(r-1)-57, 15)
        mn8 = r-1-m7
        u, right = divmod(8*(3250-r), 15)
        v = 3250-r-u
        assert (left == 0) == (right == 0) == (r % 15 == 10)
        if left == 0:
            assert min(m7, mn8, u, v) >= 0
            assert (m7+u, mn8+v) == (1729, 1520)
            assert 57 + 7*m7 - 8*mn8 == 8*v - 7*u == 0
            survivors.append(r)
    assert survivors == list(range(10, 3251, 15))
    print('k=57 independent-cell trace tests passed:', len(survivors), 'of 3250 counts')
    # Unique quotient up to relabeling when r = 10 and sizes are equal.
    balanced = 0
    matrices = set()
    for z in product((-1, 1), repeat=10):
        if sum(z):
            continue
        balanced += 1
        B = tuple(tuple((13+3*x*y)//2-8*(i == j) for j, y in enumerate(z))
                  for i, x in enumerate(z))
        assert all(sum(row) == 57 for row in B) and trace(B) == 0
        assert combine(1, multiply(B, B), 1, B) == [
            [56*(i == j)+325 for j in range(10)] for i in range(10)]
        matrices.add(B)
    assert balanced == 252 and len(matrices) == 126
    print('k=57 balanced signs:', balanced, 'labeled quotient matrices:', len(matrices))


if __name__ == '__main__':
    N = petersen()
    check_graph(N, 3)
    total = equitable = independent = 0
    sizes = set()
    for cells in partitions(10):
        total += 1
        B = quotient(N, cells)
        if B is not None:
            equitable += 1
            check_partition(N, cells, B, 1, 2)
            if trace(B) == 0:
                independent += 1
                sizes.add(len(cells))
    assert total == 115975
    print('Petersen partitions:', total, 'equitable:', equitable,
          'independent equitable:', independent, 'counts:', sorted(sizes))
    N = hoffman_singleton()
    check_graph(N, 7)
    for root, S in enumerate(N):
        cells = [{root}, S, set(range(50))-S-{root}]
        B = quotient(N, cells)
        assert B == [[0, 7, 0], [1, 0, 6], [0, 1, 6]]
        assert check_partition(N, cells, B, 2, 3) == (27, 20)
    cycles = [set(range(i, i+5)) for i in range(0, 50, 5)]
    B = quotient(N, cycles)
    assert trace(B) == 20 and check_partition(N, cycles, B, 2, 3) == (20, 20)
    print('Hoffman-Singleton: 50 distance partitions and one partition into ten cycles')
    check_degree57()
