"""Independent finite tests for route incidences and return paths, Python 3.10+."""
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


def verify_deficits(F,X,Y,d,counts):
    # For one pair of branches the blocks are allowed to vary independently.
    for U in combinations(X,d):
        images = [tuple(f[x] for x in U) for f in F.values()]
        for W in combinations(Y,d):
            full = 0
            partial = []
            for image in images:
                e = [(x,y) for x,y in zip(U,image) if y in W]
                if len(e) == d:
                    full += 1
                elif e:
                    partial.append(e)
            q = d-full
            m = len(partial)
            assert (q == m == 0) or 0 < q < m <= d*q
            assert sum(map(len,partial)) == d*q
            if d == 2:
                assert m == 2*q
            if q:
                out,incoming = dict.fromkeys(U,0),dict.fromkeys(W,0)
                for e in partial:
                    for x,y in e:
                        out[x] += 1
                        incoming[y] += 1
                assert all(v == q for v in (*out.values(),*incoming.values()))
            counts[d] += 1


def verify_paths(F,B,M,a,c,d,C,count):
    def broken(a,c):
        return any(C[x] == C[u] and C[M[a,c][x]] != C[M[a,c][u]]
                   for x,u in combinations(B[a],2))
    eligible = {j for j in B if j not in (a,c) and (broken(a,j) or broken(j,c))}
    for x in B[a]:
        footprint = {C[F[c][u]] for u in B[a] if C[u] == C[x]}
        assert footprint <= {C[F[j][x]] for j in eligible | {c}}
        assert len(footprint) <= len(eligible) + 1
    for x,u in combinations(B[a],2):
        if C[x] != C[u]:
            continue
        edges = {j:(C[f[x]],C[f[u]]) for j,f in F.items() if C[f[x]] != C[f[u]]}
        assert set(edges)-{c} <= eligible
        assert Counter(p for p,q in edges.values()) == Counter(q for p,q in edges.values())
        if len(edges) == 2:
            e,g = edges.values()
            assert e == g[::-1]
        if len(edges) == 3:
            assert len({p for p,q in edges.values()}) == 3
        if c in edges:
            start,end = edges[c]
            reachable = {end}
            while True:
                new = reachable | {q for j,(p,q) in edges.items()
                                   if j in eligible and p in reachable}
                if new == reachable:
                    break
                reachable = new
            assert start in reachable
            count[d] += 1


def main():
    N = hoffman_singleton()
    tables,incidences,paths = 0,Counter(),Counter()
    for r in N:
        B,M = matchings(N,r)
        colors = {d:{x:(a,i//d) for a in B for i,x in enumerate(sorted(B[a]))}
                  for d in (2,3)}
        for a,c in permutations(B,2):
            F = {j:{x:M[j,c][M[a,j][x]] for x in B[a]} for j in B if j not in (a,c)}
            F[c] = M[a,c]
            assert all(set(f.values()) == B[c] for f in F.values())
            assert all({f[x] for f in F.values()} == B[c] for x in B[a])
            tables += 1
            for d in (2,3):
                verify_deficits(F,B[a],B[c],d,incidences)
                verify_paths(F,B,M,a,c,d,colors[d],paths)
    assert tables == 2100 and incidences == {2:472500,3:840000}
    assert all(paths[d] for d in (2,3))
    print('Hoffman-Singleton roots=50 ordered_tables=',tables,sep='')
    for d in (2,3):
        print(f'd={d} independent_block_pairs={incidences[d]} direct_returns={paths[d]}')
    print('total_pairs=',sum(incidences.values()),' total_returns=',sum(paths.values()),sep='')


if __name__ == '__main__':
    main()
