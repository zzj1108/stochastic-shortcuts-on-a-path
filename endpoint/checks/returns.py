"""Independent BFS check on P7 and integer checks on the two recurrence families."""
from itertools import combinations
from math import sqrt
from check import bfs_gain
def triple():
    edges = [(i,j) for i,j in combinations(range(7),2) if j>i+1]
    gains = {q:bfs_gain(7,q) for k in (1,2,3) for q in combinations(edges,k)}
    def profile(q):
        return tuple(sum(gains[s] for s in combinations(q,k)) for k in (1,2,3))
    ps = {q:profile(q) for q in combinations(edges,3)}
    best = []
    for p in sorted(set(ps.values()),reverse=True):
        if not any(all(x>=y for x,y in zip(b,p)) for b in best):
            best.append(p)
    assert len(ps)==455 and best==[(44,56,21),(43,58,22),(40,57,23)]
    assert ps[((0,3),(0,6),(1,4))]==(34,50,21)
    assert ps[((0,2),(1,5),(2,5))]==(33,53,20)
    print('P7 layouts',len(ps),'distinct profiles',len(set(ps.values())))
    for p in best:
        qs=[q for q in ps if ps[q]==p]
        print(p,len(qs),'layouts, first witness',qs[0])
    print('Crossings',1-sqrt(2)/2,(5-sqrt(13))/2)
def stream(z,w):
    for _ in range(101):
        assert z*z-2*w*w == -7
        yield z+w+2
        z,w=3*z+4*w,2*z+3*w
def check():
    a,b=list(stream(5,4)),list(stream(11,8))
    assert (a[:2],b[:2]) == ([11,55],[21,113])
    for seq in (a,b):
        for i in range(99):
            assert seq[i+2]+seq[i]+8==6*seq[i+1]
    for i in range(100):
        assert a[i]<b[i]<a[i+1]
    print('Orbit terms only. The graph correspondence is eventual.')
    for i in (0,1,2,4,10):
        print(i,a[i],b[i],a[i+1],format(b[i]/a[i],'.9f'),format(a[i+1]/b[i],'.9f'))
    print('Interlacing and integer recurrence agree over 100 steps.')
if __name__=='__main__':
    triple()
    check()
