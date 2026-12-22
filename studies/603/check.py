"""Rebuild the five-position transfer polynomial and all component counts."""
from collections import Counter
from itertools import combinations,product
from math import gcd,prod
from pathlib import Path
import csv
I=range(5)
edges=list(combinations(I,2))
def partitions(n,lo=1):
 if not n:yield ()
 for a in range(lo,n+1):
  for t in partitions(n-a,a):yield (a,)+t
def basis(E,vertices):
 # Unwrapped edges go from i to j with 0 shift for differences 1,2
 # and shift -1 for differences 3,4.
 G={i:[] for i in vertices}
 for i,j in E:
  d=-(j-i>2)
  G[i].append((j,d))
  G[j].append((i,-d))
 powers=[]
 h={}
 for i in vertices:
  if i in h:continue
  h[i]=0;todo=[i];g=0
  while todo:
   x=todo.pop()
   for y,d in G[x]:
    if y not in h:h[y]=h[x]+d;todo.append(y)
    g=gcd(g,h[x]+d-h[y])
  powers.append(g)
 assert all(d in (0,1,2) for d in powers) and sum(d>0 for d in powers)<=1
 return powers.count(0),max(powers,default=0)
def layers(v):
 E=[e for e in edges if set(e)<=set(v)]
 for k in range(len(E)+1):
  yield Counter(basis(q,v) for q in combinations(E,k))
def coeff(v):
 A=Counter()
 for k,C in enumerate(layers(v)):
  for term,u in C.items():A[term]+=(-1)**k*u
 return {t:c for t,c in A.items() if c}
from itertools import combinations_with_replacement
def poly(m,f,g):
 return m**5-10*m**4+40*m**3-75*m*m+55*m-5*(m-2)*(m-3)*f-g
def perm(v):
 p=[]
 for a in v:
  z=len(p);p.extend(list(range(z+1,z+a))+[z])
 return p
def data(v):
 m=sum(v);p=perm(v)
 f=v.count(1);g=f+2*v.count(2)
 # Explicit rim cycles, no winding numbers in this enumeration.
 nextpt={(j,x):((j+1)%5,x if j!=4 else p[x]) for j in I for x in range(m)}
 blocked={q:set() for q in nextpt}
 for x,y in nextpt.items():
  for w in [y,nextpt[y]]:
   blocked[x].add(w);blocked[w].add(x)
 assert all(len(b)==4 and len({i for i,_ in b})==4 for b in blocked.values())
 # Suffix extension by disjoint masks. H records all ten pair completion arrays.
 B={x:[(1<<m)-1]*5 for x in nextpt}
 for x,b in blocked.items():
  for j,y in b:B[x][j]^=1<<y
 H=[[[0]*m for _ in range(m)] for i,j in edges]
 q=[0]*6
 def visit(v,ms):
  j=len(v)
  q[j]+=1
  if j==5:
   for h,(i,j) in zip(H,edges):h[v[i]][v[j]]+=1
   return
  mask=ms[j]
  while mask:
   bit=mask&-mask
   a=bit.bit_length()-1
   mask-=bit
   visit(v+[a],[u&b for u,b in zip(ms,B[j,a])])
 visit([],[(1<<m)-1]*5)
 assert q[5]==poly(m,f,g)
 assert q[1:4]==[m,m*(m-1),m*(m-1)*(m-2)]
 assert q[4]==m**4-6*m**3+13*m*m-10*m-2*(m-2)*f
 C=Counter()
 for h,(i,j) in zip(H,edges):
  assert sum(map(sum,h))==q[5]
  for a,b in product(range(m),repeat=2):
   if (j,b) not in blocked[i,a]:C[h[a][b]]+=1
   else:assert h[a][b]==0
 assert sum(C.values())==10*m*(m-1) and sum(x*y for x,y in C.items())==10*q[5]
 return (' '.join(map(str,v)),m,f,g,*q[3:],min(C,default=0),max(C,default=0),C[0],len(C),sum(x*x*y for x,y in C.items()))
fields='partition m f g N3 N4 N5 low high zeros support squares'.split()
def rows():
 for m in range(1,12):
  for v in partitions(m):yield data(v)
def audit():
 assert coeff(I)=={(5,0):1,(4,0):-10,(3,0):40,(2,0):-75,(2,1):-5,(1,0):55,(1,1):25,(0,1):-30,(0,2):-1}
 for v in combinations(I,4):assert coeff(v)==coeff(range(4))
 for m in range(1,12):
  for v in partitions(m):
   f=v.count(1);g=f+2*v.count(2)
   assert (m>2 or poly(m,f,g)==0) and (m!=3 or poly(m,f,g)==(3 if v==(3,) else 0))
 for v in combinations_with_replacement(range(11),5):
  if sum(v)!=11:continue
  # Valid upper bounds for each cell, using size, packing and block losses.
  U=[0,0,0,3,12,20,30,30,30,50,60]
  b=sum(U[i] for i in v)+20*v[0]*v[1]
  assert b<=83 and (v==(2,2,2,2,3) or b<=66)
  if 0 not in v and 1 in v:assert b<=64
  assert sum(i*(11-i) for i in v)>=20
 print('inclusion-exclusion and column caps passed')
if __name__=='__main__':
 if not __debug__:raise RuntimeError('enable assertions')
 audit()
 f=Path(__file__).with_name('transversals.csv')
 r=[fields]+[list(map(str,e)) for e in rows()]
 if '--emit' in __import__('sys').argv:
  with open(f,'w',newline='')as w:csv.writer(w).writerows(r)
 else:assert list(csv.reader(f.open()))==r
 print(len(r)-1,'component profiles checked. All ten pair arrays checked per profile.')
