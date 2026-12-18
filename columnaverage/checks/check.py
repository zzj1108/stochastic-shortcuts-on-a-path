"""Exact integer tests for block averages, with a separate degree-seven model."""
from itertools import combinations, permutations
from functools import lru_cache

@lru_cache(None)
def costs(d, k):
    if k == 0:
        return frozenset([0]) if d == 0 else frozenset()
    return frozenset(n*n+v for n in range(d+1) for v in costs(d-n, k-1))

def arithmetic():
    for b in (2,4,7,8,14,28):
        d = 56//b
        q = d//b
        H = d*d-min(costs(d,b))
        assert H == d*d-(2*q+1)*d+b*q*(q+1)
        def pairs(S):
            return (min(s*g for s in S for g in range(1,s)
                    if d*(57-s) <= (g-1)*H)+1)//2
        a,p=pairs(range(9,58)),pairs(range(9,57))
        assert (a,p)=={2:(23,23),4:(27,27),7:(29,40),8:(29,45),14:(29,54),28:(29,56)}[b]
        print("b=%2d d=%2d max_loss=%3d general=%d isolated=%d"%(b,d,H,a,p))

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


def bounded_checks():
    N = hoffman_singleton()
    cases = tests = 0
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
                    cases += 1
                    neighbors = {a:{c for c in A if a != c and push(F[a,c],parts[a]) != parts[c]} for a in A}
                    s = sum(bool(T) for T in neighbors.values())
                    d = 6//b
                    for a,T in neighbors.items():
                        for U in parts[a]:
                            loss = {}
                            for c in T:
                                image = {F[a,c][x] for x in U}
                                counts = [len(image & W) for W in parts[c]]
                                loss[c] = d*d-sum(v*v for v in counts)
                                assert loss[c] <= d*d-min(costs(d,b))
                            for c,n in loss.items():
                                if n:
                                    tests += 1
                                    assert d*(7-s) <= sum(loss.values())-n
    assert cases == 8750 and tests > 0
    print("degree 7, transported partitions", cases, "split-block tests", tests)

if __name__ == "__main__":
    arithmetic()
    bounded_checks()
