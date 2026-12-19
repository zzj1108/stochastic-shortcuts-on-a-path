"""Finite illustration only. No degree-57 graph is constructed.
Enumerate rows in a 35-vertex exterior, then all compatible row families.
Uses only Python 3 standard library, without precomputed planes or edges.
"""
from itertools import combinations
from collections import Counter

X=set(range(35))
T=list(map(frozenset,combinations(range(7),3)))
N=[{j for j in X if not T[i]&T[j]} for i in range(35)]
assert {len(r) for r in N}=={4}
blocks=[N[i]|{i} for i in X]

def covers(todo,chosen):
    if not todo:
        yield frozenset(chosen)
        return
    pivot=min(todo)
    for i in sorted(blocks[pivot]):
        if blocks[i]<=todo:
            yield from covers(todo-blocks[i],chosen+[i])

rows=list(covers(X,[]))
assert len(set(rows))==len(rows)==30 and all(len(r)==7 for r in rows)
def compatible(i):
    return {j for j,r in enumerate(rows) if len(rows[i]&r)==1}
neighbors=[compatible(i) for i in range(len(rows))]
# A completion needs 15 pairwise compatible distinct rows.
# Each selected row has only 14 possible partners so the family is forced.
assert all(len(r)==14 for r in neighbors)
families={frozenset(n|{i}) for i,n in enumerate(neighbors)}
assert len(families)==2
A,B=sorted(families,key=min)
assert len(A)==len(B)==15 and not A&B
assert all((s-{i})==neighbors[i] for s in families for i in s)
assert Counter(len(rows[i]&rows[j]) for i in A for j in B)=={0:120,3:105}

point=[rows[i] for i in sorted(A)]
plane=[rows[i] for i in sorted(B)]
for i in X:
 far={j for j in X if j!=i and not N[i]&N[j] and j not in N[i]}
 for j in X:
  assert len(far&N[j])==3*(j!=i and bool(N[i]&N[j]))+2*(j in far)
assert 448*42==2352*8
print('model recurrence and degree-57 edge balance')
