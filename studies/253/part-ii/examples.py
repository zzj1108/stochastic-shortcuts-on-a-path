"""Enumerate planes in two explicit designs, with no third-party packages."""
from itertools import combinations, product
from collections import Counter
from math import comb


def field(q):
    if q in (2, 3, 5, 7):
        return (lambda a, b: (a+b) % q), (lambda a, b: (a*b) % q)
    # Polynomial coefficients in increasing order, monic term implicit.
    p, coeffs = {4: (2, (1, 1)), 8: (2, (1, 1, 0)), 9: (3, (1, 0))}[q]
    n = len(coeffs)
    digits = [[a//p**i % p for i in range(n)] for a in range(q)]

    def pack(row):
        return sum((row[i] % p)*p**i for i in range(n))

    def add(a, b):
        return pack([i+j for i, j in zip(digits[a], digits[b])])

    def mul(a, b):
        t = [0]*(2*n-1)
        for i, u in enumerate(digits[a]):
            for j, v in enumerate(digits[b]):
                t[i+j] += u*v
        for k in range(2*n-2, n-1, -1):
            for j, c in enumerate(coeffs):
                t[k-n+j] -= t[k]*c
        return pack(t)
    return add, mul


def run(q):
    plus, times = field(q)
    F = range(q)
    A = [[plus(x, y) for y in F] for x in F]
    M = [[times(x, y) for y in F] for x in F]
    assert all(sorted(M[x]) == list(F) for x in F if x)
    vec = list(product(F, repeat=3))
    ids = {x: i for i, x in enumerate(vec)}
    directions = [x for x in vec if next((t for t in x if t), 0) == 1]
    n = q**3
    r = q*q+q+1
    v = n+r
    assert len(directions) == r
    lines = {}
    for i, d in enumerate(directions, n):
        parts, unused = [], set(range(n))
        while unused:
            u = vec[min(unused)]
            part = {ids[tuple(A[a][M[t][b]] for a, b in zip(u, d))] for t in F}
            assert len(part) == q and part <= unused
            unused -= part
            parts.append(sorted(part))
        lines[i] = parts
    affine = [line+[i] for i in lines for line in lines[i]]

    def normal(d, a):
        return A[M[d[0]][a[0]]][A[M[d[1]][a[1]]][M[d[2]][a[2]]]]

    old = [sorted(n+i for i, d in enumerate(directions) if normal(d, a) == 0)
           for a in directions]
    swap = {n: n+1, n+1: n}
    new = [sorted(swap.get(i, i) for i in line) for line in old]

    def count(infty):
        pairs = bytearray(v*v)
        for line in affine + infty:
            assert len(line) == q+1
            for a, b in combinations(line, 2):
                assert 0 <= a < b < v and not pairs[a*v+b]
                pairs[a*v+b] = 1
        assert sum(pairs) == comb(v, 2)
        # Every plane other than infinity meets it in exactly one line b.
        # Join affine points along each direction of b. Each has q^2-1
        # neighbours. A q^2-component is a clique and completes b to a plane.
        # Conversely the affine part of any plane on b is such a component.
        total = 1
        for b in infty:
            parent = list(range(n))

            def root(i):
                while parent[i] != i:
                    parent[i] = parent[parent[i]]
                    i = parent[i]
                return i
            for d in b:
                for part in lines[d]:
                    u = root(part[0])
                    for j in part[1:]:
                        parent[root(j)] = u
            sizes = Counter(root(i) for i in range(n))
            total += sum(t == q*q for t in sizes.values())
        return total

    full, switched = count(old), count(new)
    assert (full, switched) == (v, v-2*q*q)
    print(q, v, comb(v, 2), full, switched)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without -O so all incidence checks execute.")
    print("q v pairs_per_design classical_planes switched_planes")
    for order in [2, 3, 4, 5, 7, 8, 9]:
        run(order)
