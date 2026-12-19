from model import *

O=[(u//7,v//7,v%7) for u,v in E if u%7==0]
assert len(O)==336
edges=set(range(336));arcs=[]
while edges:
 u=O[min(edges)][0];v=u
 while True:
  k=min(k for k in edges if v in O[k][:2]);edges.remove(k)
  a,b,d=O[k];w=a+b-v
  arcs.append((v,w,k));v=w
  if v==u:break
bags=[[] for _ in range(7)]
for j in range(21):
 mat={}
 def aug(a,seen):
  for x,b,k in arcs:
   if x!=a or b in seen:continue
   seen.add(b)
   if b not in mat or aug(mat[b][0],seen):
    mat[b]=(a,b,k);return True
  return False
 for a in range(16):assert aug(a,set())
 for e in mat.values():arcs.remove(e);bags[j//3].append(e[2])
from itertools import permutations
def hole(c,y):
 i=c%8;j=cols[i^(c//8)]
 # row [1,i] or infinity. column covector [1,j] or infinity. O = xI+yJ
 r,s=(1,i) if i<7 else (0,1)
 u,v=(1,j) if j<7 else (0,1)
 return (3*s*u+r*v)*y*pow((u*r+v*s)%7,-1,7)%7
for cols in permutations(range(8)):
 try:slopes=[hole(i,1) for i in range(16)];break
 except ValueError:pass
print(cols);print([hole(i,1) for i in range(16)])
def solve(B,y):
 masks=[127^(1<<hole(c,y)) for c in range(16)]
 sol={}
 def dfs(todo):
  if not todo:return True
  best=8
  for i in todo:
   a,b,d=O[i];m=masks[a]&((masks[b]|(masks[b]<<7))>>d)
   n=m.bit_count()
   if not n:return False
   if n<best:best=n;k=i;l=m
  a,b,d=O[k]
  while l:
   x=(l&-l).bit_length()-1;l&=l-1
   masks[a]^=1<<x;masks[b]^=1<<((x+d)%7)
   sol[k]=x
   if dfs(todo-{k}):return True
   masks[a]^=1<<x;masks[b]^=1<<((x+d)%7)
  return False
 assert dfs(set(B))
 return sol
with open('seed.txt','w') as f:
 for y,B in enumerate(bags):
  for k,x in sorted(solve(B,y).items()):
   a,b,d=O[k];print(y,7*a+x,7*b+(x+d)%7,file=f)
