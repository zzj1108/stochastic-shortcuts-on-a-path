from itertools import product
V=range(112)
G=[set() for x in V]
def add(u,v):
 assert u!=v and v not in G[u]
 G[u].add(v);G[v].add(u)
for i,t in product(range(8),range(7)):add(14*i+t,14*i+7+t)
for l in open('volt.txt'):
 i,j,z,x,y,w=map(int,l.split())
 for a,b,t in product(range(2),range(2),range(7)):
  u,v=(-1)**a,(-1)**b
  add(14*i+7*a+t,56+14*j+7*b+(t+z+x*u+y*v+w*u*v)%7)
def row(v):return v//7%8
def col(v):return row(v)^(v//56)
for v in V:
 N=G[v]|{v}
 assert len(N)==8 and len(set(map(row,N)))==len(set(map(col,N)))==8
 assert len(N.union(*(G[u] for u in N)))==50
def eligible(a,b):
 return row(a)!=row(b) and col(a)!=col(b) and b not in G[a] and not G[a]&G[b]
H=[{b for b in V if eligible(a,b)} for a in V]
E=[(a,b) for a in V for b in H[a] if a<b]
assert all(len(h)==42 for h in H) and len(E)==2352
