"""Recompute four-state differences and audit the BFS output. Use Python 3.10+."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb, sqrt
from pathlib import Path

def gain(n, edges):
    d=[[abs(i-j) for j in range(n)] for i in range(n)]
    for i,j in edges:
        assert 0<=i<j-1<n-1
        d[i][j]=d[j][i]=1
    for k in range(n):
        for i in range(n):
            for j in range(n):
                d[i][j]=min(d[i][j],d[i][k]+d[k][j])
    return sum(j-i-d[i][j] for i,j in combinations(range(n),2))

def profile(edges):
    return tuple(sum(gain(40,e) for e in combinations(edges,i)) for i in (1,2,3))

def reflect(edges):
    return tuple(sorted((39-j,39-i) for i,j in edges))

objects={
    'L':((5,24),(5,34),(14,34)), 'C':((5,23),(5,34),(14,34)),
    'D':((5,23),(5,34),(15,34)), 'R':((4,23),(4,34),(15,34))}
data=Path(__file__).with_name('bfs.txt').read_text().splitlines()
assert data[0]==f"{comb(40,2)-39} shortcuts, {comb(741,3)} triples, 8 exceptions"
seen={}
for line in data[1:]:
    s,t,u,a,b,c,d,e,f=map(int,line.split())
    layout=((a,b),(c,d),(e,f))
    assert (s,t,u)==profile(layout)
    seen[layout]=(s,t,u)
assert len(seen)==len(data)-1==8
assert set(seen)==set(objects.values())|set(map(reflect,objects.values()))
for k,w in objects.items():
    s,t,u=seen[w]
    control=[16*s+i*t+j*u for i,j in [(36,81),(68,225),(100,625)]]
    print(k,s,t,u,control)
    if k=='C':assert control==[1252485,2663861,5685221]
    assert seen[reflect(w)]==seen[w]
    assert any(v>=b for v,b in zip(control,[1252485,2663861,5685221]))
for n,i,j,h,target in [(18,2,10,6,(24,3,-19,2)),(26,3,15,9,(51,5,-39,3)),
                        (40,5,23,14,(135,9,-66,6))]:
    k=n-1-i
    f,g=(i,j),(i,k)
    row=tuple(gain(n,common+[(h,k)])-gain(n,common+[(h+1,k)]) for common in ([],[f],[g],[f,g]))
    assert row==target
    a,b,neg_c,d=row
    c=-neg_c
    def loss(t):
        return b<c*t and 4*t*d*a<(t*c-b)**2
    assert loss(1) and loss(Q(998,1000)) and loss(Q(997,1000))==(n!=40)
    if n==40:
        assert not loss(Q(997894651,10**9)) and loss(Q(99789466,10**8))
    print(n,row,'discriminant',(c-b)**2-4*a*d,'cutoff %.10f'%(((sqrt(a*d)+sqrt(a*d+b*c))/c)**2))
for x in [(33-sqrt(553))/4,Q(9,2),5,(sqrt(4017)-27)/6]:
    print('x %.10f    p %.10f'%(x,x/(1+x)))
