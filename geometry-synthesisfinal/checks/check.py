"""Finite illustration only. No degree-57 graph is constructed.
Enumerate rows in a 35-vertex exterior, then all compatible row families.
Uses only Python 3 standard library, without precomputed planes or edges.
"""
# Model background: P. R. Hafner, On the Graphs of Hoffman-Singleton
# and Higman-Sims, Remarks 41-42. https://www.math.auckland.ac.nz/~hafner/his.pdf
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

def rebuild(order):
    adj=[set(s) for s in N]
    for i in order:
        v=len(adj)
        adj.append(set(rows[i]))
        for t in rows[i]:
            adj[t].add(v)
    return adj

def verify(adj):
    assert len(adj)==50
    for i,s in enumerate(adj):
        assert len(s)==7 and i not in s
        assert all(i in adj[j] for j in s)
        assert all((j in s)+len(s&adj[j])==1 for j in range(50) if i!=j)
    assert all(adj[i]&X==N[i] for i in X)

def exchange(adj,indices):
    result=[s&X for s in adj[:35]]
    for i in indices:
        R=set(rows[i])
        deleted={x for x in range(35,50) if adj[x]&R}
        assert len(deleted)==7
        S=(set(range(35,50))-deleted)|R
        assert len(S)==15 and all(not adj[x]&S for x in S)
        v=len(result)
        result.append(R)
        for j in R:
            result[j].add(v)
    return result

G=rebuild(sorted(A))
H=exchange(G,sorted(B))
assert H==rebuild(sorted(B))
verify(G)
verify(H)
assert exchange(H,sorted(A))==G
print('35 exterior vertices, 30 rows, 2 disjoint families of size 15')
print('Both replacements satisfy all 1225 pair tests per graph. Round trip exact.')
def check_geometry(adj,alternative):
    C=set(range(35,50))
    lines=[adj[i]&C for i in range(35)]
    assert all(len(l)==3 for l in lines)
    join={}
    for l in lines:
        for pair in combinations(sorted(l),2):
            assert pair not in join
            join[pair]=l
    assert len(join)==105
    planes={frozenset().union(*(lines[i] for i in rows[j])) for j in alternative}
    assert len(planes)==15
    seen=Counter()
    for x in C:
        for l in lines:
            if x in l:continue
            F=frozenset().union(*(join[tuple(sorted((x,u)))] for u in l))
            assert len(F)==7 and F in planes
            assert all(join[pair]<=F for pair in combinations(sorted(F),2))
            seen[F]+=1
    assert set(seen)==planes and set(seen.values())=={28}
    print('All',sum(seen.values()),'nonincident trials pass. Planes:',len(seen))
check_geometry(G,B)
check_geometry(H,A)
# Separate arithmetic check of the degree-57 identity.
assert 400*(2850-57)==1117200
assert 49*57*(400-320)==223440
