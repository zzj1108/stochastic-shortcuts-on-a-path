"""Python 3. Run with no arguments for synthetic tests, or with graph.json.
Input object: N is a list of 3250 neighbor lists indexed from zero.
C is a list of 400 vertex indices. No external packages needed.
"""
from collections import Counter
from itertools import combinations,product
import json,sys

def missing(labels,pools):
    covered=set()
    for P,n in pools.items():
        if n==49 and len(P)==8 and P<=labels:
            covered.update(combinations(sorted(P),2))
    return next((p for p in combinations(sorted(labels),2) if p not in covered),None)

def test_graph(N,C):
    N=list(map(set,N))
    C=set(C)
    V=set(range(3250))
    if len(N)!=3250 or len(C)!=400 or not C<=V:
        raise ValueError('wrong vertex set')
    for x,S in enumerate(N):
        if len(S)!=57 or x in S or not S<=V or any(x not in N[y] for y in S):
            raise ValueError('expected a simple undirected 57-regular graph')
        if x in C and S&C:
            raise ValueError('C is not independent')
        if len({x}|S|set().union(*(N[y] for y in S)))!=3250:
            raise ValueError('diameter exceeds two')
    for x in sorted(C):
        label={u:y for y in N[x] for u in (N[y]&C)-{x}}
        counts=Counter(frozenset(label[u] for u in N[z]&C) for z in V-C-N[x])
        pair=missing(N[x],counts)
        if pair is not None:
            return ('failed at x, pair',x,pair)
    return 'Local155 holds for this input'

def demo():
    # Abstract PG(2,7) labels only. No graph is constructed.
    pts=[v for v in product(range(7),repeat=3) if next((i for i in v if i),0)==1]
    lines=[frozenset(i for i,p in enumerate(pts) if sum(a*b for a,b in zip(p,l))%7==0)
           for l in pts]
    counts=Counter({l:49 for l in lines})
    labels=set(range(57))
    assert len(counts)==len(pts)==57 and sum(counts.values())==2793
    assert missing(labels,counts) is None
    counts[lines[0]]-=1
    assert set(missing(labels,counts))<=lines[0]
    assert [d+1 for d in range(399,401) if d<=320 or d==400]==[401]
    print('Synthetic pair coverage passes. Damaged fiber fails. No Moore graph tested.')

if __name__=='__main__':
    if len(sys.argv)==1:demo()
    else:
        with open(sys.argv[1]) as f:print(test_graph(**json.load(f)))
