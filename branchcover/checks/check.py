"""Compare table tests with the adjacency definition. Python 3.10+, stdlib only."""
from itertools import combinations, product, permutations
from math import comb


def build(k, choices):
    """Convert one permutation per unordered pair into a reversible array."""
    P = {}
    for (i, j), p in zip(combinations(range(k), 2), choices, strict=True):
        assert sorted(p) == list(range(k-1))
        P[i, j] = p
        P[j, i] = tuple(p.index(b) for b in range(k-1))
    return P


def as_graph(k, P):
    # Vertex 0 is the root, 1..k are parents, remaining vertices are leaves.
    def leaf(i, a):
        return 1 + k + (k-1)*i + a

    N = [set() for _ in range(k*k+1)]

    def join(u, v):
        assert u != v and v not in N[u]
        N[u].add(v)
        N[v].add(u)

    for i in range(k):
        join(0, 1+i)
        for a in range(k-1):
            join(1+i, leaf(i, a))
    for i, j in combinations(range(k), 2):
        for a, b in enumerate(P[i, j]):
            join(leaf(i, a), leaf(j, b))
    assert all(len(s) == k for s in N)
    return all(len(N[x] & N[y]) + (y in N[x]) == 1
               for x, y in combinations(range(len(N)), 2))


def row_table(k, P, i, j):
    A = range(k-1)
    table = [[0 for _ in A] for _ in A]
    for a in A:
        table[a][P[i, j][a]] += 1
        for t in range(k):
            if t != i and t != j:
                table[a][P[t, j][P[i, t][a]]] += 1
    assert all(sum(row) == k-1 for row in table)
    assert all(sum(col) == k-1 for col in zip(*table))
    return table


def check(k, P):
    valid = as_graph(k, P)
    all_pass = True
    for i, j in combinations(range(k), 2):
        if (i+j) % 2:  # alternate the chosen directions
            i, j = j, i
        T = row_table(k, P, i, j)
        u, v = i % (k-1), j % (k-1)
        exact = all(n == 1 for row in T for n in row)
        reduced = all(n == 1 for a, row in enumerate(T) if a != u
                      for b, n in enumerate(row) if b != v)
        assert exact == reduced
        all_pass &= reduced
    assert all_pass == valid
    return valid


def hoffman_singleton():
    # Two groups of five 5-cycles. A vertex (i,j) in the first group
    # is joined to (t, i*t+j mod 5) in the second group.
    N = [set() for _ in range(50)]
    for a, b in combinations(range(50), 2):
        i, j = divmod(a, 5)
        t, s = divmod(b, 5)
        if t < 5:
            yes = i == t and (s-j) % 5 in (1, 4)
        elif i >= 5:
            yes = i == t and (s-j) % 5 in (2, 3)
        else:
            yes = (i*t+j-s) % 5 == 0
        if yes:
            N[a].add(b)
            N[b].add(a)
    assert all(len(s) == 7 for s in N)
    assert all(len(N[x] & N[y]) + (y in N[x]) == 1
               for x, y in combinations(range(50), 2))
    return N


def extract(N, root):
    B = [sorted(N[parent] - {root}) for parent in sorted(N[root])]
    assert len(set().union(*B)) == 42
    for X, Y in combinations(B, 2):
        p = []
        for x in X:
            [y] = N[x].intersection(Y)
            p.append(Y.index(y))
        yield tuple(p)


if __name__ == '__main__':
    for k in (2, 3, 4):
        total = accepted = 0
        for seq in product(permutations(range(k-1)), repeat=comb(k, 2)):
            accepted += check(k, build(k, seq))
            total += 1
        print(f'k={k} labeled arrays={total} accepted={accepted}')
    N = hoffman_singleton()
    for root in range(50):
        assert check(7, build(7, extract(N, root)))
    print('k=7 Hoffman-Singleton roots accepted=50')
    arrays = list(extract(N, 0))
    rejected = 0
    for t, p in enumerate(arrays):
        for a, b in combinations(range(6), 2):
            q = list(p)
            q[a], q[b] = q[b], q[a]
            mutated = arrays[:t] + [tuple(q)] + arrays[t+1:]
            assert not check(7, build(7, mutated))
            rejected += 1
    print(f'k=7 one-matching transpositions rejected={rejected}')
    full, reduced = comb(57, 2) * 56**2, comb(57, 2) * 55**2
    print(f'k=57 counts only, full={full} reduced={reduced} omitted={full-reduced}')
