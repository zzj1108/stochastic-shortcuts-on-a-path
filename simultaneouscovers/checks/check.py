"""Exhaust the five labelled symbol cycles over one fixed OA(25,5,5,2).
Check the degree-57 spectral arithmetic separately. Uses the standard library.
"""
from collections import Counter
from itertools import combinations, permutations, product


def pair(a, b):
    return min(a, b), max(a, b)


def cycles():
    for tail in permutations(range(1, 5)):
        if tail[0] < tail[-1]:  # start with zero and choose one orientation
            seq = (0,) + tail
            yield frozenset(pair(a, b) for a, b in zip(seq, seq[1:] + seq[:1]))


def edge(N, x, y):
    assert x != y and y not in N[x]
    N[x].add(y)
    N[y].add(x)


def small():
    symbols = range(5)
    C = tuple(cycles())
    assert len(C) == len(set(C)) == 12
    rows = range(25)
    col = [[(j + c*i) % 5 for i, j in product(symbols, repeat=2)] for c in symbols]
    for i, j in combinations(symbols, 2):
        assert set(zip(col[i], col[j])) == set(product(symbols, repeat=2))
    pairs = list(combinations(rows, 2))

    # Each mask deletes pairs that coincide or are adjacent in one column.
    masks = [[sum(1 << n for n, (x, y) in enumerate(pairs)
                  if col[c][x] != col[c][y] and pair(col[c][x], col[c][y]) not in H)
              for H in C] for c in symbols]
    degrees = Counter()
    for options in product(range(12), repeat=5):
        mask = (1 << len(pairs)) - 1
        for c, h in enumerate(options):
            mask &= masks[c][h]
        size = mask.bit_count()
        degrees[size] += 1
        # 25 rows of degree two require 25 edges. At most 25 are available.
        assert size <= 25
        if size < 25:
            continue
        N = [set() for _ in range(50)]
        for n, (x, y) in enumerate(pairs):
            if mask & (1 << n):
                edge(N, x, y)
        assert all(len(N[x]) == 2 for x in rows)
        for x, y in pairs:
            common = len(N[x] & N[y])
            shared = sum(q[x] == q[y] for q in col)
            assert (x in N[y]) + common + shared == 1
        for c, h in enumerate(options):
            H = C[h]
            for x in rows:
                allowed = {a for a in symbols if a != col[c][x] and pair(a, col[c][x]) not in H}
                assert {col[c][y] for y in N[x] if y < 25} == allowed
            for a, b in H:
                edge(N, 25+5*c+a, 25+5*c+b)
            for x in rows:
                edge(N, x, 25+5*c+col[c][x])
        assert all(len(n) == 7 for n in N)
        for a, b in combinations(range(50), 2):
            assert (b in N[a]) + len(N[a] & N[b]) == 1
        # The two survivors have a common cyclic difference, 1 or 2.
        assert len(set(options)) == 1
        assert len({min(b-a, 5+a-b) for a, b in C[options[0]]}) == 1
    assert sum(degrees.values()) == 12**5 and degrees[25] == 2
    print("OA(25,5,5,2) labelled inputs:", sum(degrees.values()))
    print("Admissible row pairs -> number of inputs:", sorted(degrees.items()))
    print("Survivors with 25 row edges: 2. Both pass every route and cover test.")


def spectral():
    k, r, s, m, d = 57, 7, 50, 15, 42
    n = s*s
    assert n+m*s == k*k+1 and s+r == d+m == k
    assert 1 + m*(s-1) + d*d == n
    # Degree-seven symbol eigenvalues and multiplicities from the Moore identity.
    assert 2**2+2 == (-3)**2-3 == r-1
    assert 1+28+21 == s and 7+2*28-3*21 == 0
    lifting = {-3: m*28, 2: m*21}
    assert 7**2+7 == (-8)**2-8 == k-1
    remaining_trace = -d - sum(e*a for e, a in lifting.items())
    a, rem = divmod(remaining_trace + 8*d*d, 15)
    assert rem == 0
    spectrum = {d: 1, **lifting, 7: a, -8: d*d-a}
    assert spectrum == {42: 1, 7: 980, 2: 315, -3: 420, -8: 784}
    traces = [sum(e**p * t for e, t in spectrum.items()) for p in range(5)]
    assert traces == [n, 0, n*d, 0, n*d*(2*d-1)]
    print("Degree 57 arithmetic only. Row spectrum:", sorted(spectrum.items(), reverse=True))
    print("Traces of powers 0 through 4:", traces)


if __name__ == "__main__":
    small()
    spectral()
