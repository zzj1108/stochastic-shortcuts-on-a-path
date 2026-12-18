"""Independent integer checks for the equality argument, using only Python."""
from collections import Counter
from itertools import combinations


def hoffman_singleton():
    """Five pentagons, five pentagrams and the cross edges modulo 5."""
    N = {x: set() for x in range(50)}
    for x, y in combinations(N, 2):
        a, b = divmod(x, 5)
        c, d = divmod(y, 5)
        if c < 5:
            edge = a == c and (d-b) % 5 in (1, 4)
        elif a >= 5:
            edge = a == c and (d-b) % 5 in (2, 3)
        else:
            edge = (a*c+b-d) % 5 == 0
        if edge:
            N[x].add(y)
            N[y].add(x)
    assert all(len(N[x]) == 7 for x in N)
    assert all(len(N[x] & N[y]) + (y in N[x]) == 1 for x, y in combinations(N, 2))
    return N


def split_check(N, B, b):
    """One deterministic split per root and b. Compute the actual commutator."""
    d = 6//b
    P = [[0]*50 for _ in N]
    for U in B.values():
        for i, x in enumerate(sorted(U)):
            for j, y in enumerate(sorted(U)):
                P[x][y] = b*(i//d == j//d)-1
    AP = [[sum(P[z][y] for z in N[x]) for y in N] for x in N]
    D = [[AP[x][y]-AP[y][x] for y in N] for x in N]
    K = [[sum(D[z][y] for z in N[x])-2*D[x][y] for y in N] for x in N]
    rows = {x for x in N if any(D[x])}
    active = {a for a in B if B[a] & rows}
    assert len(active) >= 5
    for U in B.values():
        assert all(D[x][y] == 0 for x in U for y in U)
    for x in N:
        for y in N:
            assert K[y][x]-K[x][y] == 5*D[x][y]
            assert not K[x][y] or (x in rows and y in rows)
            assert sum(K[z][y] for z in N[x]) == -3*K[x][y]
            assert sum(K[x][z] for z in N[y]) == 2*K[x][y]
    return len(active)


def saturated_test(N, B, S):
    """A nonzero equality vector, and a local nonsymmetric test matrix."""
    branch = {x: i for i in S for x in B[i]}
    U = set(branch)
    assert len(U) == 24
    H = {x: N[x] & U for x in U}
    start = min(U)
    f = {start: 1}
    todo = [start]
    while todo:
        x = todo.pop()
        for y in H[x]:
            if y not in f:
                f[y] = -f[x]
                todo.append(y)
            assert f[y] == -f[x]
    assert f.keys() == U
    assert all(sum(f.get(z, 0) for z in N[x]) == -3*f.get(x, 0) for x in N)
    assert all(sum(f[x] for x in B[i]) == 0 for i in S)
    M = {x: {branch[z]: z for z in H[x]} for x in U}
    assert all(len(H[x]) == 3 and set(M[x]) == set(S)-{branch[x]} for x in U)

    # T acts only on H. Its columns reverse sign and it is symmetric
    # on each diagonal branch rectangle. Its right eigenvalue is 1.
    alpha = dict(zip(S, (-3, -1, 1, 3)))
    T = {x: {y: f[x]*f[y]*alpha[branch[y]] for y in U} for x in U}
    R = {x: {y: sum(T[x][z] for z in H[y]) for y in U} for x in U}
    assert T == R
    cross = 0
    for x in U:
        a = branch[x]
        for y in U:
            c = branch[y]
            if a == c:
                assert T[x][y] == T[y][x]
                continue
            assert T[y][x] != T[x][y]
            assert T[y][M[x][c]] == -T[x][y]
            for i in S:
                if i != a and i != c:
                    assert T[y][M[x][i]] == T[x][M[y][i]]
            assert R[y][x]+T[x][y] == R[x][y]+T[y][x]
            cross += 1
    return cross


def small_graph():
    N = hoffman_singleton()
    shapes = Counter()
    cases = cross = 0
    for r in N:
        B = {a: N[a]-{r} for a in sorted(N[r])}
        for b in (2, 3):
            shapes[b, split_check(N, B, b)] += 1
        for S in combinations(B, 4):
            cases += 1
            cross += saturated_test(N, B, S)
    assert cases == 1750 and cross == 756000
    print('k=7: selected splits (b,active) counts', sorted(shapes.items()))
    print('k=7: connected bipartite four-branch sets with full -3 eigenvector', cases)
    print('k=7: ordered cross pairs tested for local right eigenvalue 1', cross)


def degree_count():
    print('k=57: b d min_active lower_pairs lower_pairs_if_isolated')
    for b in (2, 4, 7, 8, 14, 28):
        d = 56//b
        q, rem = divmod(d, b)
        # Minimum sum of squares of b nonnegative integers with sum d.
        loss = d*d - (b-rem)*q*q - rem*(q+1)**2
        assert loss == d*d+b*q*(q+1)-(2*q+1)*d
        feasible = [(s, m) for s in range(10, 58) for m in range(1, s)
                    if (57-s)*d <= (m-1)*loss]
        first = min(s for s, m in feasible)
        general = min((s*m+1)//2 for s, m in feasible)
        isolated = min((s*m+1)//2 for s, m in feasible if s < 57)
        assert first == max(10, b+2)
        assert general == (25 if b == 2 else 29)
        assert isolated == {2:25, 4:30, 7:40, 8:45, 14:54, 28:56}[b]
        print(b, d, first, general, isolated)


if __name__ == '__main__':
    small_graph()
    degree_count()
