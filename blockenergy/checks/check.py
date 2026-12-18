"""Independent integer checks for the local degree bound, using only Python."""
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


def local_test(N, B, F, parts, b, stats):
    """Compute D and R=(A+I)D independently of the mismatch degrees."""
    bad = {a: {c for c in B if a != c and push(F[a, c], parts[a]) != parts[c]}
           for a in B}
    S = {a for a in B if bad[a]}
    s = len(S)
    assert all(a in bad[c] for a in S for c in bad[a])
    owner = {x: a for a in B for x in B[a]}
    active = {x for x in owner if owner[x] in S}
    P = [[0]*50 for _ in N]
    for a in B:
        for block in parts[a]:
            for x in block:
                for y in B[a]:
                    P[x][y] = b*(y in block)-1
    AP = [[sum(P[z][y] for z in N[x]) for y in N] for x in N]
    D = [[AP[x][y]-AP[y][x] for y in N] for x in N]
    R = [[D[x][y]+sum(D[z][y] for z in N[x]) for y in N] for x in N]
    for a in B:
        g = len(bad[a])
        if g:
            stats['active_branches'] += 1
            assert g*(s-1) >= 6
            if g*(s-1) == 6:
                stats['equality_branches'] += 1
        assert {owner[x] for y in B[a] for x in owner if D[x][y]} == bad[a]
        assert any(D[x][y] == b for y in B[a] for x in owner) == bool(g)
    for y in N:
        g = len(bad[owner[y]]) if y in owner else 0
        for x in N:
            assert D[x][y] in (-b, 0, b)
            assert R[x][y] == -sum(D[x][z] for z in N[y])
            assert sum(R[z][y] for z in N[x]) == 6*D[x][y]
            assert abs(R[x][y]) <= b*g
            assert x in active or R[x][y] == 0
            if D[x][y] == b:
                stats['positive_entries'] += 1
                U = N[x] & active
                assert len(U) == s-1
                assert sum(R[z][y] for z in U) == 6*b <= len(U)*b*g
                if g*(s-1) == 6:
                    stats['saturated_entries'] += 1
                    assert all(R[z][y] == b*g for z in U)
    return s


def marked_search(B, choices, b):
    """Enumerate equality cases with a marked positive-degree branch.

    Since 1 <= g < s <= 7, equality forces (s,g)=(4,2) or (7,1).
    The former has an inactive branch and hence is transported from it.
    The latter is transported from the marked branch except at one target.
    """
    direct = marked = 0
    for a in B:
        for p in range(len(choices[a])):
            base = {c: choices[a][p][c] for c in B}
            degree = {c: sum(choices[c][base[c]][i] != base[i] for i in B)
                      for c in B}
            assert degree[a] == 0 and sum(g > 0 for g in degree.values()) == 6
            direct += 1
            for c in B:
                if a == c:
                    continue
                # Remove comparisons involving c, then insert its new partition.
                kept = [(degree[i] - (choices[i][base[i]][c] != base[c]),
                         choices[i][base[i]][c]) for i in B if i != c]
                for j in range(len(choices[c])):
                    if j == base[c]:
                        continue
                    # c already fails with a. The marked degree of a is one.
                    s = 1 + sum(old + (expected != j) > 0 for old, expected in kept)
                    assert s == 7
                    marked += 1
    assert (direct, marked) == {2: (70, 3780), 3: (105, 8820)}[b]
    return direct, marked


def small_graph():
    N = hoffman_singleton()
    for b in (2, 3):
        counts = Counter()
        for r in N:
            B = {a: N[a]-{r} for a in sorted(N[r])}
            F = {}
            for a in B:
                for c in B:
                    if a == c:
                        F[a, c] = {x: x for x in B[a]}
                    else:
                        F[a, c] = {}
                        for x in B[a]:
                            y, = N[x] & B[c]
                            F[a, c][x] = y
            parts = {a: list(partitions(B[a], 6//b)) for a in B}
            # Index the image of each possible partition under each matching.
            index = {a: {p:i for i,p in enumerate(parts[a])} for a in B}
            choices = {a: [{c:index[c][push(F[a, c], p)] for c in B}
                            for p in parts[a]] for a in B}
            direct, marked = marked_search(B, choices, b)
            counts['transported'] += direct
            counts['marked_equalities'] += marked

            # Directly test full matrices on three systems at every root.
            # The first uses consecutive blocks independently on each branch.
            free = {i: parts[i][0] for i in B}
            a, c = min(B), max(B)
            transported = {i: parts[i][choices[a][0][i]] for i in B}
            altered = dict(transported)
            altered[c] = next(p for p in parts[c] if p != transported[c])
            for system, expected in ((free, 7), (transported, 6), (altered, 7)):
                assert local_test(N, B, F, system, b, counts) == expected
                counts['matrix_cases'] += 1
        assert counts['matrix_cases'] == 150
        assert counts['saturated_entries'] > 0
        print(f'k=7 b={b} roots={len(N)}')
        print('matrix sample:', ' '.join(f'{key}={counts[key]}' for key in
              ('matrix_cases','active_branches','equality_branches','positive_entries',
               'saturated_entries')))
        print('exhaustive:', f"transported={counts['transported']}",
              'marked_(s,g)=(4,2): 0', f"marked_(s,g)=(7,1): {counts['marked_equalities']}")


def degree_count():
    print('k=57: pair lower bounds from averaging and s>=10, then also g*(s-1)>=56')
    print('b d old new old_if_s<57 new_if_s<57 minimizing_(s,g)_if_s<57 equality_(s,g)')
    for b in (2, 4, 7, 8, 14, 28):
        d = 56//b
        q, rem = divmod(d, b)
        loss = d*d - (b-rem)*q*q - rem*(q+1)**2
        assert loss == d*d+b*q*(q+1)-(2*q+1)*d
        old = [(s,g) for s in range(10,58) for g in range(1,s)
               if (57-s)*d <= (g-1)*loss]
        new = [(s,g) for s,g in old if g*(s-1) >= 56]
        def lower(feasible, limit):
            return min((s*g+1)//2 for s,g in feasible if s <= limit)
        before, after = lower(old,57), lower(new,57)
        prev_iso, iso = lower(old,56), lower(new,56)
        assert before == (25 if b == 2 else 29) and after == 29
        assert prev_iso == {2:25, 4:30, 7:40, 8:45, 14:54, 28:56}[b]
        assert iso == {2:30, 4:33, 7:40, 8:45, 14:54, 28:56}[b]
        print(b, d, before, after, prev_iso, iso,
              [(s,g) for s,g in new if s < 57 and (s*g+1)//2 == iso],
              [(s,g) for s,g in new if g*(s-1) == 56])


if __name__ == '__main__':
    small_graph()
    degree_count()
