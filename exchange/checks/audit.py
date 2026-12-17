"""Recalculate the paper's examples by breadth-first search and integer arithmetic."""
from itertools import combinations
from replace import certificate, distances, edges, intact, measure, trial


def F(d):
    return sum((h+1)*(d-1-2*h) for h in range(d//2))


def small(n):
    choices = edges(n)
    tests = intervals = inserts = 0
    for k in range(1, min(4, (n-1)//2)+1):
        s = (n-1)//k
        for bg in combinations(choices, k-1):
            blocks = intact(n, bg, k)
            assert blocks
            tests += 1
            for a in blocks:
                matrix = distances(n, bg)[0]
                assert all(matrix[i][j] == j-i for i in range(a, a+s+1) for j in range(i, a+s+1))
                intervals += 1
            for e in choices:
                if e in bg:
                    continue
                d, delta = measure(n, bg, e)
                assert F(d) <= delta and 4*delta <= n*n*(d-1)
                inserts += 1
            if k == 3:
                s,t,l,r,m = trial(n)
                for a in blocks:
                    f = a+l, a+l+2*t
                    assert f not in bg
                    for subset in [(), (bg[0],), (bg[1],), bg]:
                        assert measure(n, subset, f)[1] >= m
    print(n, tests, intervals, inserts)
    distances.cache_clear()


def coeff(b):
    def p(q):
        n = b+30*q
        m = trial(n)[-1]
        return 6*(392*m-n*n*(n-9))
    a,b,c,d = map(p, range(4))
    return 6*a, -11*a+18*b-9*c+2*d, 6*a-15*b+12*c-3*d, -a+3*b-3*c+d


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    print("n, backgrounds, isometric blocks, edge insertions")
    for n in range(7,11):
        small(n)
    print("b, coefficients of 6 P_b(q) in ascending powers")
    for b in range(7,37):
        c = coeff(b)
        assert c[0] > 0 and min(c[1:]) >= 0
        print(b, *c)
    for n in range(7,100001):
        s,t,l,r,m = trial(n)
        assert s == 2*t+l+r and min(l,r,t-1) >= 0
        assert 392*m > n*n*(n-9)
        if n >= 106:
            assert 4*m > n*n
        q,b = divmod(n-7,30)
        assert sum(a*q**i for i,a in enumerate(coeff(b+7))) == 36*(392*m-n*n*(n-9))
    for n in range(7,90):
        s,t,l,r,m = trial(n)
        assert measure(s+1, (), (l,l+2*t))[1] == m
        assert measure(n, (), (0,n-1))[1] == F(n-1)
    distances.cache_clear()
    print("Rounding inequalities checked up to n = 100000.")
    print("For n = 105, 106, the trial gives (n, 4M, n^2)")
    for n in [105,106]:
        print(n,4*trial(n)[-1],n*n)
    for edge in [(19,23),(20,23)]:
        result = certificate(106,(18,20),((18,24),edge))
        assert min(result) > 0
    print("All checks passed.")
