"""Independent arithmetic checks at size 398; no third-party imports.

Enumerate exactly all external deviation histograms at the two raw moments.
Apply local necessary inequalities, without assuming any graph exists.
"""

from collections import Counter
from functools import lru_cache

K = 57
S = 398
N = K**2 + 1
OUT = N - S
FIRST = 8 * OUT - K * S
SECOND = 64 * OUT - 16 * K * S + S * (S + K - 1)


def profiles():
    # Each value other than 0 or 1 incurs positive cost. At the end the
    # first moment fixes the number of ones, and OUT fixes the zeros.
    loss = SECOND - FIRST
    values = sorted((d for d in range(8 - K, 9) if 0 < d*(d-1) <= loss),
                    key=lambda d: -d*(d-1))

    def rec(i, left, needed, space, hist):
        if i == len(values):
            if left == 0 and 0 <= needed <= space:
                yield {**hist, 1: needed, 0: space-needed}
            return
        d = values[i]
        cost = d * (d-1)
        for j in range(min(space, left // cost) + 1):
            if j:
                hist[d] = j
            yield from rec(i+1, left-cost*j, needed-d*j, space-j, hist)
        hist.pop(d, None)

    yield from rec(0, loss, FIRST, OUT, {})


@lru_cache(None)
def locally_possible(d, W):
    if d < 0:
        # M is the total negative weight in the neighborhood of x.
        a = -d
        return any(W >= a + (6-a)*M
                   for M in range(7*a - 2, W - a + 1))
    if d > 2:
        return W >= (d - 2) * (55 - 7*d)
    return True


def check():
    assert (OUT, FIRST, SECOND) == (2852, 130, 244)
    # Verify the completed distribution from two nonadjacent missing points.
    completed = {8: 2, 2: 1, 1: 2*(K-1), 0: OUT - 3 - 2*(K-1)}
    assert sum((8-d)*j for d,j in completed.items()) == K*S
    assert sum((8-d)**2*j for d,j in completed.items()) == S*(S+K-1)
    # Check that an all-small profile cannot contain even one 1.
    ones = 2*FIRST - SECOND
    assert 0 < ones < 1 + K - (2+7)
    count = Counter()
    allowed = set()
    counts = set()
    for f in profiles():
        assert sum(f.values()) == OUT
        assert sum(j*d for d,j in f.items()) == FIRST
        assert sum(j*d*d for d,j in f.items()) == SECOND
        count["raw"] += 1
        W = sum(-j*d for d,j in f.items() if d < 0)
        assert sum(j*d*(d-1) for d,j in f.items() if d < 0) <= 114
        assert W <= 57
        if not W:
            count["nonnegative"] += 1
        if not all(locally_possible(d, W) for d in f):
            continue
        if not W:
            if 8 in f:
                count["with_free_vertex"] += 1
                # A free vertex gives a 399-set, so Paper 55 gives completion.
                if f == completed:
                    count["completed_profile"] += 1
            else:
                assert f == {0: OUT - 73, 1: 16, 2: 57}
                count["impossible_low"] += 1
            continue
        # The 399-completion theorem excludes simultaneous 8 and a negative entry.
        if 8 in f:
            count["mixed"] += 1
            continue
        n = sum(j for d,j in f.items() if d < 0)
        assert 26 <= n <= 57
        assert not (-2 in f and -5 in f)
        counts.add(n)
        allowed.update(8 - d for d,j in f.items() if j)
        count["obstructed_candidates"] += 1
    assert count["completed_profile"] == count["impossible_low"] == 1
    assert allowed <= {1,5,6,7,8,9,10,13}
    print("Exterior count and moments:", OUT, FIRST, SECOND)
    print("All two-moment histograms:", count["raw"])
    print("Nonnegative histograms:", count["nonnegative"])
    print("Nonnegative after two-layer inequalities, no 8:", count["impossible_low"])
    print("Nonnegative after two-layer inequalities, with 8:", count["with_free_vertex"])
    print("After applying the 399-completion theorem, by exterior hits:",
          dict(sorted((8-d,j) for d,j in completed.items())))
    print("With free vertex and negative, ruled out by completion:", count["mixed"])
    print("No free vertex and a negative entry after local inequalities:",
          count["obstructed_candidates"])
    print("Range of counts above eight:", min(counts), max(counts))
    print("Union of allowed exterior hits in these histograms:", sorted(allowed))
    print("These are arithmetic candidates. Graph realizability is not tested.")


if __name__ == "__main__":
    check()
