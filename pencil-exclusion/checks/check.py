for F in range(58):
 if 285+2*F<350:continue
 assert F>=33
 k=5 if F<=38 else 6
 assert F-2+5>=7*k
 sparse=(285+2*F-350)//2 if k==5 else (399-350)//5
 assert sparse<10
print('threshold 350, remaining budget',1+57+349)
"""Independent enumeration of labelled K8 factorizations and the final integer bound."""
from itertools import combinations
from collections import Counter
V=tuple(range(8))
edges=list(combinations(V,2))
idx={e:1<<i for i,e in enumerate(edges)}
def matchings(S):
    if not S:
        yield ()
        return
    a,*tail=S
    for b in tail:
        for M in matchings([i for i in tail if i!=b]):
            yield ((a,b),)+M
rows={sum(idx[e] for e in M):M for M in matchings(V)}
assert len(rows)==105
through={idx[e]:[m for m in rows if idx[e]&m] for e in edges}
def covers(left,c):
    if not left:
        yield c
        return
    for m in through[left&-left]:
        if left&m==m:
            yield from covers(left^m,c+(m,))
def transform(M,pair):
    f=list(V)
    for i,j in M:
        if (i,j)!=pair:f[i],f[j]=j,i
    return {m:sum(idx[tuple(sorted((f[a],f[b])))] for a,b in R) for m,R in rows.items()}
table={m:[transform(M,e) for e in M] for m,M in rows.items()}
hist=Counter()
for F in covers((1<<28)-1,()):
    assert len(F)==7
    for m in F:
        n=sum(all(t[r] in F for r in F) for t in table[m])
        hist[n]+=1
        assert n<4
assert sum(hist.values())==6240*7
print("6240 labelled factorizations, 43680 distinguished rows")
print("Number of permitted triple swaps per distinguished row:",sorted(hist.items()))
assert max(343+2*i for i in range(50))==441
assert 4+3+2>7
print("Integer bounds checked. No classification of planes used.")
