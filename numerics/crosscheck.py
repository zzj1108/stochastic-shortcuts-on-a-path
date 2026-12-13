"""Independent shortest-path checks, and certificates for the larger exact cases."""
from collections import deque
from fractions import Fraction
from itertools import combinations
from math import comb
from verify import one_gain, enumerate_path


def bfs_sum(n, shortcuts):
    adjacent = [[] for _ in range(n)]
    for a,b in list(zip(range(n-1),range(1,n))) + list(shortcuts):
        adjacent[a].append(b)
        adjacent[b].append(a)
    total = 0
    for x in range(n):
        distance = [-1]*n
        distance[x] = 0
        queue = deque([x])
        while queue:
            a = queue.popleft()
            for b in adjacent[a]:
                if distance[b] == -1:
                    distance[b] = distance[a]+1
                    queue.append(b)
        total += sum(distance[x+1:])
    return total


def bfs_check(n):
    chords = [(i,j) for i,j in combinations(range(n),2) if j>i+1]
    w = bfs_sum(n,[])
    g = {e:w-bfs_sum(n,[e]) for e in chords}
    for e in chords:
        assert g[e]==one_gain(n,*e)
    records = [(g[e]+g[f], w-bfs_sum(n,[e,f])) for e,f in combinations(chords,2)]
    s0,t0 = max(records)
    breaks = [Fraction(s0-s,s0-s+t-t0) for s,t in records if s<s0 and t>t0]
    row = enumerate_path(n)
    assert (s0,t0)==tuple(row[1:3])
    assert (min(breaks) if breaks else None)==(Fraction(*row[-2:]) if row[-1] else None)


def certificate(l, m):
    # Exact units throughout. Equality would suffice, strict is stronger.
    n = 2*(l+m+1)
    a,b = l,l+2*m+1
    q,u,v = (a,b), (a,b-1), (a+1,b)
    M = one_gain(n,*q)
    J = (l+1)*(m-l-1)
    assert M-one_gain(n,*u)==M-one_gain(n,*v)==1
    margin = None
    for x,y in combinations(range(n),2):
        if y-x<2 or (x,y) in (q,u,v):
            continue
        gap = M-one_gain(n,x,y)
        radius = abs(x-a)+abs(y-b)
        bound = J*(gap-1)-comb(n,2)*(radius+1)
        margin = bound if margin is None else min(margin, bound)
    assert margin > 0
    return n,Fraction(1,1+J),margin


if __name__=='__main__':
    for count in range(4,13):
        bfs_check(count)
    print('BFS checks passed for n = 4,...,12')
    for l,m in [(43,62),(253,359)]:
        print('n, first threshold, certificate margin:',*certificate(l,m))
    for m in range(3,9):
        for l in range(1,m):
            n=2*(l+m+1)
            a,b=l,l+2*m+1
            q,u,v=(a,b),(a,b-1),(a+1,b)
            assert bfs_sum(n,[q,u])-bfs_sum(n,[u,v])==(l+1)*(m-l-1)
    print('Two-layout difference verified by BFS on 27 auxiliary cases')
