"""Check the degree-57 rational arithmetic and enumerate the degree-7 analogue."""
from fractions import Fraction as Q
from itertools import combinations, permutations


def blocks56():
    for b in range(2, 56):
        if 56 % b:
            continue
        d = 56 // b
        V = range(56)
        P = [[b * (x // d == y // d) - 1 for y in V] for x in V]
        assert all(sum(row) == 0 for row in P)
        assert all(P[x][y] == P[y][x] for x in V for y in V)
        assert all(sum(P[x][z]*P[z][y] for z in V) == 56*P[x][y]
                   for x in V for y in V)
        tr = 57 * sum(P[x][x] for x in V)
        assert tr == 3192*(b-1)
        m7 = Q(8*tr, 840)
        m8 = Q(7*57*(b-1), 15)
        assert m7 + m8 == 57*(b-1) and 7*m7 == 8*m8
        assert m7.denominator == m8.denominator == 5
        print(f'b={b:2} d={d:2} trace={tr:5} m(7)={m7} m(-8)={m8}')


def hoffman_singleton():
    V = range(50)
    def edge(x,y):
        a,b = divmod(x,5)
        c,d = divmod(y,5)
        if c < 5:
            return a == c and (d-b) % 5 in (1,4)
        if a >= 5:
            return a == c and (d-b) % 5 in (2,3)
        return (a*c+b-d) % 5 == 0
    N = {x:set() for x in V}
    for x,y in combinations(V,2):
        if edge(x,y):
            N[x].add(y)
            N[y].add(x)
    assert all(len(N[x]) == 7 for x in V)
    assert all(len(N[x] & N[y]) + (y in N[x]) == 1 for x,y in combinations(V,2))
    return N


def partitions(S, d):
    """Choose the part containing the least remaining element, then recurse."""
    if not S:
        yield frozenset()
        return
    x = min(S)
    for T in combinations(sorted(S-{x}), d-1):
        B = frozenset((x,*T))
        for rest in partitions(S-B,d):
            yield rest | {B}


def push(f, part):
    return frozenset(frozenset(f[x] for x in block) for block in part)


def check_transport():
    N = hoffman_singleton()
    counts = {2:0,3:0}
    anchors = 0
    for r,A in N.items():
        B = {a: N[a]-{r} for a in A}
        M = {}
        for a,b in permutations(A,2):
            M[a,b] = {}
            for x in B[a]:
                y, = N[x] & B[b]
                M[a,b][x] = y
        for a in A:
            anchors += 1
            # The identity and transports around three-branch loops cover the orbit.
            for x in B[a]:
                orbit = {x}
                orbit.update(M[c,a][M[b,c][M[a,b][x]]] for b,c in permutations(A-{a},2))
                assert orbit == B[a]
            for b in (2,3):
                for part in partitions(B[a],6//b):
                    counts[b] += 1
                    # A compatible extension is already determined by the anchor.
                    T = {i:push(M[a,i],part) for i in A-{a}}
                    assert any(push(M[i,j],T[i]) != T[j] for i,j in combinations(A-{a},2))
    assert anchors == 350 and counts == {2:3500,3:5250}
    print(f'k=7 roots={len(N)} anchors={anchors} b=2 cases={counts[2]} b=3 cases={counts[3]} compatible=0')


if __name__ == '__main__':
    blocks56()
    check_transport()
