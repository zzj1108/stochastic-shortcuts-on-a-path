"""Enumerate all rooted branch pairs in three models using only the Python standard library."""
from itertools import combinations, permutations

def models():
    V=range(5)
    yield 2,V,{(a,b) for a,b in combinations(V,2) if (b-a)%5 in (1,4)}
    V=range(10)
    L=list(combinations(range(5),2))
    yield 3,V,{(a,b) for a,b in combinations(V,2) if not set(L[a])&set(L[b])}
    V=range(50)
    def adj(a,b):
        i,j=divmod(a,5)
        k,l=divmod(b,5)
        if k<5:return i==k and (l-j)%5 in (1,4)
        if i>=5:return i==k and (l-j)%5 in (2,3)
        return (i*k+j-l)%5==0
    yield 7,V,{(a,b) for a,b in combinations(V,2) if adj(a,b)}
def neighborhoods(k,V,E):
    N={x:{y for u,y in E if u==x}|{y for y,v in E if v==x} for x in V}
    assert all(len(N[x])==k for x in V)
    assert all(len(N[x]&N[y])+(y in N[x])==1 for x,y in combinations(V,2))
    return N

def verify(k,V,E):
    N = neighborhoods(k,V,E)
    assert len(V) == k*k+1
    rows = cells = squares = 0
    for r in V:
        parents = N[r]
        B = {a:N[a]-{r} for a in parents}
        assert all(len(S)==k-1 for S in B.values())
        assert set.union(*B.values()) == set(V)-parents-{r}
        assert sum(map(len,B.values())) == len(set.union(*B.values()))
        assert all(not (N[x] & S) for S in B.values() for x in S)
        maps = {}
        for a,b in permutations(parents,2):
            p = maps[a,b] = {}
            for x in B[a]:
                # Unpacking enforces both existence and uniqueness.
                y, = N[x] & B[b]
                p[x] = y
            assert set(p.values()) == B[b]
        for a,b in permutations(parents,2):
            indices = parents-{a}
            square = {}
            for x in B[a]:
                assert maps[b,a][maps[a,b][x]] == x
                for y in B[b]:
                    choices = [i for i in parents-{a,b}
                               if maps[i,b][maps[a,i][x]] == y]
                    if maps[a,b][x] == y:
                        choices.append(b)
                    i, = choices
                    square[x,y] = i
                    common = N[x] & N[y]
                    if i==b:
                        assert not common and y in N[x]
                    else:
                        assert common == {maps[a,i][x]} and y not in N[x]
                    cells += 1
                assert {square[x,y] for y in B[b]} == indices
                rows += 1
            for y in B[b]:
                assert {square[x,y] for x in B[a]} == indices
            squares += 1
    assert squares == len(V)*k*(k-1)
    assert cells == squares*(k-1)**2
    print(f'k={k} roots={len(V)} ordered_squares={squares} rows={rows} cells={cells}')
    return squares,cells

if __name__ == '__main__':
    results = [verify(*model) for model in models()]
    print('All models:',sum(s for s,_ in results),'squares,',sum(c for _,c in results),'cells')
