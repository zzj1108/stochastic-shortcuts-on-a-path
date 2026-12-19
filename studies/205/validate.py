from model import *
from pathlib import Path
seed=[tuple(map(int,l.split())) for l in open('seed.txt')]
cols=(0,1,4,5,2,3,6,7)
def pt(i):return (1,i) if i<7 else (0,1)
def proj(c,M):
 r,s=pt(c%8);u,v=pt(cols[col(c*7)])
 a,b,d,e=M
 return (u*(a*r+b*s)+v*(d*r+e*s))*pow((u*r+v*s)%7,-1,7)%7
def O(x,y):return x,3*y,y,x
def shift(t,x):return (t//7)*7+(t+x)%7
def inv(m,n=(0,0,0,0)):
 a,b,c,d=[x-y for x,y in zip(m,n)]
 return (a*d-b*c)%7!=0
def check():
 used=set()
 for y,x in product(range(7),repeat=2):
  pairs=[(shift(a,x),shift(b,x)) for j,a,b in seed if y==j]
  assert len(pairs)==48
  assert {i for e in pairs for i in e}==set(V)-{7*c+proj(c,O(x,y)) for c in range(16)}
  used.update(pairs)
 assert used==set(E)
 print('49 geometric omission sets, 2352 edges verified')
if __name__=='__main__':check()
