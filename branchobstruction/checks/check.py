"""Independent integer checks. No degree-57 graph is assumed as input."""
from collections import Counter
from itertools import combinations, permutations


def arithmetic():
    print("k=57: b d min_active lower_ordered lower_unordered anchored_unordered minimizing_(s,g)")
    for b in (2, 4, 7, 8, 14, 28):
        d = 56 // b
        # g is the smallest mismatch degree on the active set.
        feasible = [(s,g) for s in range(9,58) for g in range(1,s)
                    if 57-s <= (g-1)*(d-1)]
        assert feasible and all(s >= b+2 for s,g in feasible)
        least = min(s for s,g in feasible)
        lower = min(s*g for s,g in feasible)
        assert lower == (27 if b == 2 else 45 if b == 4 else 57)
        assert least == max(9,b+2)
        # An undirected pair is counted in two orientations.
        anchored = min(s*g for s,g in feasible if s < 57)
        assert anchored == {2:27,4:45,7:72,8:90,14:108,28:112}[b]
        print(b,d,least,lower,(lower+1)//2,(anchored+1)//2,[(s,g) for s,g in feasible if s*g == lower])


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


def mask(vertices):
    return sum(1 << x for x in vertices)


def verify_witness(N, M, pos, neg, support):
    """Use D/b as the integral discrepancy, and project to eigenvalue -3."""
    for y in pos:
        P,Q = pos[y],neg[y]
        if not P:
            continue
        v = [(M[x]&P).bit_count() - (M[x]&Q).bit_count()
             - 2*(((P>>x)&1)-((Q>>x)&1)) for x in N]
        if any(v):
            break
    else:
        raise AssertionError("no negative spectral witness")
    assert all(sum(v[z] for z in N[x]) == -3*v[x] for x in N)
    nz = mask(x for x in N if v[x])
    assert nz & ~support == 0
    x = max(N, key=lambda z:abs(v[z]))
    assert (M[x]&nz).bit_count() >= 3
    assert (M[x]&support).bit_count() >= 3


def check_case(N,M,A,B,F,parts,b):
    d = 6//b
    # For y in branch a and candidate x in branch c, the two indicators
    # are membership of x in the transported part of y and in the actual
    # part of its mate. Store the signs of each column D[:,y] as bit sets.
    pos,neg = {},{}
    blocks = {}
    for a in A:
        blocks[a] = {}
        for block in parts[a]:
            bits = mask(block)
            for y in block:
                blocks[a][y] = bits
                pos[y] = neg[y] = 0
    bad = {a:set() for a in A}
    peak = 0
    for a,c in permutations(A,2):
        mate = F[a,c]
        for block in parts[a]:
            image = mask(mate[y] for y in block)
            for y in block:
                actual = blocks[c][mate[y]]
                if image == actual:
                    continue
                p,q = image & ~actual, actual & ~image
                np,nq = p.bit_count(),q.bit_count()
                assert 0 < np == nq <= d-1
                peak = max(peak,np)
                pos[y] |= p
                neg[y] |= q
                bad[a].add(c)
        assert (c in bad[a]) == (push(mate,parts[a]) != parts[c])
    support = mask(y for y in pos if pos[y] or neg[y])
    assert support != 0
    active = {a for a in A if bad[a]}
    assert active == {a for a in A if mask(B[a]) & support}
    s = len(active)
    assert 4 <= s <= 7
    for a in active:
        assert all(a in bad[c] for c in bad[a])
        g = len(bad[a])
        assert 1 <= g < s
        assert 7-s <= (g-1)*(d-1)
    verify_witness(N,M,pos,neg,support)
    ordered = sum(map(len,bad.values()))
    assert ordered % 2 == 0
    return s,ordered//2,peak


def bounded_checks():
    N = hoffman_singleton()
    M = {x:mask(N[x]) for x in N}
    counts = {b:Counter() for b in (2,3)}
    for r in N:
        A = sorted(N[r])
        B = {a:N[a]-{r} for a in A}
        F = {}
        for a,c in permutations(A,2):
            F[a,c] = {}
            for x in B[a]:
                y, = N[x] & B[c]
                F[a,c][x] = y
        for anchor in A:
            for b in (2,3):
                # Enumerate every partition on the anchor, with all other
                # partitions transported directly. Not all global partitions.
                for part in partitions(B[anchor],6//b):
                    parts = {a:push(F[anchor,a],part) for a in A if a != anchor}
                    parts[anchor] = part
                    result = check_case(N,M,A,B,F,parts,b)
                    counts[b][result] += 1
    for b,C in counts.items():
        n = sum(C.values())
        assert n == (3500 if b == 2 else 5250)
        print(f'k=7 roots={len(N)} anchors={len(N)*7} b={b} d={6//b} cases={n}')
        print('(active,unordered,peak_sign_count):',sorted(C.items()))


if __name__ == '__main__':
    arithmetic()
    bounded_checks()
