"""Enumerate signed sizes, then verify the integer quotients. Python 3.10+."""
from collections import Counter
from functools import cache
from math import isqrt


@cache
def entry(x, y):
    """Off-diagonal entry required by a pair of signed sizes, or None."""
    s, e = x
    t, f = y
    radicand = s*(400-s)*t*(400-t)
    z = isqrt(radicand)
    if z*z != radicand:
        return None
    q, r = divmod(s*t + e*f*z, 50*s)
    return q if r == 0 and 0 <= q <= min(57, t) else None


def compatible(x, y):
    return entry(x, y) is not None and entry(y, x) is not None


def canonical(seq):
    # Signs are determined up to simultaneous reversal. A zero component
    # occurs only at size 400, where we store sign 0.
    return max(tuple(sorted(seq)), tuple(sorted((a, -e) for a, e in seq)))


def matrix(cells):
    return [[0 if i == j else entry(x, y) for j, y in enumerate(cells)]
            for i, x in enumerate(cells)]


def verify(cells, B):
    sizes = [s for s, e in cells]
    assert sum(sizes) == 3250 and len(cells) == 10
    for i, row in enumerate(B):
        assert row[i] == 0 and sum(row) == 57
        for j, u in enumerate(row):
            assert sizes[i]*u == sizes[j]*B[j][i]
            assert sum(row[k]*B[k][j] for k in range(10))+u == (
                56*(i == j)+sizes[j])


def extend(chosen, options, remaining):
    # Candidate types are in nonincreasing order of size. Reuse is allowed.
    k = 10-len(chosen)
    if k == 0:
        if remaining == 0:
            yield chosen
        return
    for i, x in enumerate(options):
        s = x[0]
        if k*s < remaining:
            break
        if s+k-1 > remaining:
            continue
        tail = [z for z in options[i:] if compatible(x, z)]
        yield from extend(chosen+[x], tail, remaining-s)


def search():
    candidates, passing = set(), set()
    for largest in range(325, 401):
        pivot = (largest, 1 if largest < 400 else 0)
        options = [(t, e) for t in range(largest, 0, -1)
                   for e in ((1, -1) if t < 400 else (0,))
                   if compatible(pivot, (t, e))]
        for cells in extend([pivot], options, 3250-largest):
            key = canonical(cells)
            if key in candidates:
                continue
            candidates.add(key)
            B = matrix(key)
            if all(sum(row) == 57 for row in B):
                verify(key, B)
                passing.add(key)
    print('Signed lists with integral pair entries and total size 3250:', len(candidates))
    print('Survivors after row sums and full quotient checks:', len(passing))
    return passing


def pair_table():
    # Independent check of the short arithmetic table used in the manuscript.
    pairs = {s: set() for s in range(325, 401)}
    odd = set()
    for s, row in pairs.items():
        for t in range(1, s+1):
            for u in range(9):
                v, r = divmod(s*u, t)
                if r or v > 57:
                    continue
                if 25*u*v + 4*(s+t) == 1600+s*u:
                    row.add(t)
                    if u % 2:
                        odd.add(s)
    assert odd == {325, 330, 350, 375, 399, 400}
    print('Admissible cell sizes by largest odd-row candidate:')
    for s in sorted(odd):
        print(s, sorted(pairs[s]))


if __name__ == '__main__':
    pair_table()
    types = search()
    expected = [
        [(325, 1)]*5+[(325, -1)]*5,
        [(375, 1)]*5+[(375, -1)]+[(250, 1)]+[(250, -1)]*3,
        [(375, 1)]*3+[(375, -1)]*3+[(250, 1)]*2+[(250, -1)]*2,
        [(399, 1)]*8+[(57, -1), (1, -1)]
    ]
    assert types == {canonical(t) for t in expected}
    for cells in sorted(types):
        print('Signed sizes and multiplicities:', sorted(Counter(cells).items()))
