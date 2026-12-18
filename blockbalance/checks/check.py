"""Independent exact checks for the leaf bound and discrepancy identities."""
from collections import Counter
from itertools import combinations, permutations
def hoffman_singleton():
    def adjacent(x,y):
        i,j = divmod(x,5)
        k,l = divmod(y,5)
        if k < 5:
            return i == k and (l-j) % 5 in (1,4)
        if i >= 5:
            return i == k and (l-j) % 5 in (2,3)
        return (i*k+j-l) % 5 == 0
    N = {x:set() for x in range(50)}
    for x,y in combinations(N,2):
        if adjacent(x,y):
            N[x].add(y)
            N[y].add(x)
    assert all(len(S) == 7 for S in N.values())
    assert all(len(N[x] & N[y]) + (y in N[x]) == 1 for x,y in combinations(N,2))
    return N


def matchings(N,r):
    B = {a:N[a]-{r} for a in N[r]}
    M = {}
    for a,c in permutations(B,2):
        M[a,c] = {}
        for x in B[a]:
            y, = B[c] & N[x]
            M[a,c][x] = y
        assert set(M[a,c].values()) == B[c]
    return B,M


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



def abstract_graphs():
    n = 6
    edges = list(combinations(range(n),2))
    count = eq = 0
    for mask in range(1 << len(edges)):
        F = {v:set() for v in range(n)}
        for p,(a,c) in enumerate(edges):
            if mask & (1 << p):
                F[a].add(c)
                F[c].add(a)
        if any(len(F[a]) == len(F[c]) == 1 for a in F for c in F[a]):
            continue
        S = {a for a in F if F[a]}
        paths = True
        while S:
            start = S.pop()
            reached = {start}
            while True:
                more = reached | set().union(*(F[v] for v in reached))
                if more == reached:
                    break
                reached = more
            paths &= len(reached) == 3 and sum(len(F[v]) for v in reached) == 4
            S -= reached
        s = sum(bool(F[v]) for v in F)
        e = mask.bit_count()
        assert 2*s <= 3*e and (2*s == 3*e) == paths
        eq += paths
        count += 1
    print(f'labeled_graphs={1<<len(edges)} without_isolated_edge={count} equality={eq}')


def matrices():
    # Fix root 0. Prescribe a leaf a by transporting its partition directly
    # everywhere except to c, and take every incompatible partition at c.
    N = hoffman_singleton()
    B,M = matchings(N,0)
    for d in (2,3):
        P = {a:list(partitions(B[a],d)) for a in B}
        types = Counter()
        leaves = Counter()
        for a,c in permutations(B,2):
            for Q in P[a]:
                L = {i:push(M[a,i],Q) for i in B if i != a}
                L[a] = Q
                avoided = L[c]
                for Qc in P[c]:
                    if Qc == avoided:
                        continue
                    L[c] = Qc
                    C = {x:U for i in B for U in L[i] for x in U}
                    F = {i:{j for j in B if j != i and push(M[i,j],L[i]) != L[j]}
                         for i in B}
                    assert F[a] == {c} and len(F[c]) >= 2
                    assert all(F.values())
                    # D divided by the number of blocks.
                    def D(i,j,x,y):
                        return (M[i,j][x] in C[y]) - (M[j,i][y] in C[x])
                    e = sum(map(len,F.values())) // 2
                    assert 3*e >= 2*len(B)
                    centers = Counter(next(iter(F[i])) for i in B if len(F[i]) == 1)
                    if len(centers) >= 2:
                        assert max(centers.values()) <= d-1
                    types[e] += 1
                    for j in B:
                        if len(F[j]) != 1 or j == a:
                            continue
                        k, = F[j]
                        assert j != c and a != k
                        for x in B[a]:
                            for y in B[j]:
                                m,n = M[j,c][y],M[a,k][x]
                                assert D(a,c,x,m) == D(j,k,y,n)
                        if k == c:
                            assert push(M[a,c],Q) == push(M[j,c],L[j]) != Qc
                            leaves['same'] += 1
                        else:
                            leaves['different'] += 1
                            for U in Q:
                                targets = {C[M[a,c][x]] for x in U}
                                assert len(targets) <= 2
                                for W in targets:
                                    t = sum(M[a,c][x] in W for x in U)
                                    if t < d:
                                        R = {M[c,j][y] for y in W}
                                        T = {M[a,k][x] for x in U}
                                        assert sum(M[j,k][z] in T for z in R) == d-t
        print(f'HS root=0 d={d} marked_leaves={sum(types.values())} '
              f'edge_histogram={sorted(types.items())} ordered_leaf_pairs={sorted(leaves.items())}')


def rectangles():
    count = 0
    for d in range(2,6):
        for q in range(1,(1<<d)-1):
            for r in range(1,(1<<d)-1):
                if q.bit_count() != r.bit_count():
                    continue
                # Equality q[x]-r[y]=u[y]-v[x] requires q[x]+v[x]=r[y]+u[y].
                # Try every binary v, then every binary u on the other side.
                for v in range(1<<d):
                    a = {((q>>x)&1) + ((v>>x)&1) for x in range(d)}
                    if len(a) != 1:
                        continue
                    for u in range(1<<d):
                        if a != {((r>>y)&1) + ((u>>y)&1) for y in range(d)}:
                            continue
                        assert q.bit_count()+v.bit_count() == d
                        assert r.bit_count()+u.bit_count() == d
                        count += 1
    print(f'complementary_rectangles={count}')


if __name__ == '__main__':
    abstract_graphs()
    matrices()
    rectangles()
