"""Independent integer checks for the endpoint bound, using only Python."""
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


def endpoint_test(N, B, F, parts, b, expected_s, counts, slack):
    """Count failed matchings directly, then compare with D and ADA."""
    bad = {a: {c for c in B if a != c and push(F[a, c], parts[a]) != parts[c]}
           for a in B}
    assert all(a in bad[c] for a in B for c in bad[a])
    S = {a for a in B if bad[a]}
    assert len(S) == expected_s
    pairs = [(a, c) for a, c in combinations(sorted(S), 2) if c in bad[a]]
    e = len(pairs)
    assert 2*e == sum(len(bad[a]) for a in S)
    assert e > 0

    P = [[0]*len(N) for _ in N]
    for a in B:
        for block in parts[a]:
            for x in block:
                for y in B[a]:
                    P[x][y] = b*(y in block)-1
    AP = [[sum(P[z][y] for z in N[x]) for y in N] for x in N]
    D = [[AP[x][y]-AP[y][x] for y in N] for x in N]
    DA = [[sum(D[x][z] for z in N[y]) for y in N] for x in N]
    ADA = [[sum(DA[z][y] for z in N[x]) for y in N] for x in N]
    owner = {x: a for a in B for x in B[a]}
    for x in N:
        for y in N:
            assert ADA[x][y] == -6*D[x][y]
            if D[x][y]:
                assert abs(D[x][y]) == b and owner[x] in bad[owner[y]]
                counts['nonzero_entries'] += 1
    counts['matrix_entries'] += len(N)**2

    # For x in branch c and y in branch a, erase row c and column a
    # from the directed failure relation. Expand the sum on surviving pairs.
    for a, c in pairs:
        remaining = [(i, j) for i in S-{c} for j in S-{a} if j in bad[i]]
        ga, gc = len(bad[a]), len(bad[c])
        assert len(remaining) == 2*e-ga-gc+1
        assert 5+ga+gc <= 2*e
        slack[2*e-5-ga-gc] += 1
        counts['unordered_failures'] += 1
        witnesses = [(x, y) for x in B[c] for y in B[a] if D[x][y]]
        assert witnesses
        for x, y in witnesses:
            signs=[]
            for u,v in ((x,y),(y,x)):
                f=[D[w][v] for w in N]
                neg=[w for w in N[u] if f[w]*f[u]<0]
                signs.append(bool(neg))
                g=len(bad[owner[v]])
                for w in neg:
                    counts['opposite']+=1
                    H=lambda q: sum(f[k] for k in N[q])
                    val=sum(H(k) for k in N[u]-{w})-sum(H(k) for k in N[w]-{u})
                    assert val==6*(f[u]-f[w])
                    assert 4 <= (len(S)-3)*g
            assert any(signs)
            terms = [D[F[c, i][x]][F[a, j][y]] for i, j in remaining]
            assert sum(terms) == ADA[x][y]
            assert 6*b <= sum(map(abs, terms)) <= len(remaining)*b
            counts['expansions'] += 1
    counts['systems'] += 1


def small_graph():
    N = hoffman_singleton()
    print('k=7 Hoffman-Singleton graph, selected systems from Paper 68')
    print('50 roots per b. One system per type and root. No enumeration of all splits.')
    print('free: consecutive blocks separately in each sorted branch')
    print('direct: transport from the least branch index')
    print('altered: change the greatest branch index to its first different partition')
    for b in (2, 3):
        counts = Counter()
        slack = Counter()
        by_type = Counter()
        for r in N:
            B = {a: N[a]-{r} for a in sorted(N[r])}
            F = {}
            for a in B:
                for c in B:
                    if a != c:
                        F[a, c] = {}
                        for x in B[a]:
                            y, = N[x] & B[c]
                            F[a, c][x] = y
            free = {i: next(partitions(B[i], 6//b)) for i in B}
            a, c = min(B), max(B)
            direct = {i: push(F[a, i], free[a]) if i != a else free[a] for i in B}
            altered = dict(direct)
            altered[c] = next(p for p in partitions(B[c], 6//b) if p != direct[c])
            for label, system, expected in (('free', free, 7), ('direct', direct, 6),
                                             ('altered', altered, 7)):
                old = counts['unordered_failures']
                endpoint_test(N, B, F, system, b, expected, counts, slack)
                by_type[label] += counts['unordered_failures']-old
        assert counts['systems'] == 150
        assert counts['matrix_entries'] == 375000
        assert 2*counts['expansions'] == counts['nonzero_entries']
        assert counts['unordered_failures'] == sum(slack.values()) == sum(by_type.values())
        print(f'k=7 b={b}', ' '.join(f'{key}={counts[key]}' for key in
              ('systems', 'matrix_entries', 'nonzero_entries', 'unordered_failures',
               'expansions')))
        print('unordered failures by type:', sorted(by_type.items()))
        print("Opposite directions",counts["opposite"])
small_graph()
assert (16-3)*4 < 54
