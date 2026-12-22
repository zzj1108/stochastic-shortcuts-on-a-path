from fractions import Fraction as F
from itertools import product, combinations_with_replacement
from pathlib import Path
import json
I=range(5)
def fac(x):return x*(x-1)
def cost(u):
 r=sum(u)
 if r<5:return fac(r)
 if 5 in u:return 0
 return sum(map(fac,u))
def cf(u,j,k):
 return u[j]*(u[k]-(j==k))
def model(v):
 ids=[(j,k) for j,k in combinations_with_replacement(I,2) if cf(v,j,k)]
 b=[20*cf(v,j,k) for j,k in ids]
 R=[u for u in product(*(range(1+min(5,5*a//3)) for a in v)) if 2<=sum(u)<=5]
 A=[[cf(u,j,k) for u in R] for j,k in ids]
 return ids,R,A,b,list(map(cost,R))
def profiles():
 for v in combinations_with_replacement(range(12),5):
  if sum(v)==11 and max(v)<11:yield v
def extended(v):
 ids,R,A,b,c=model(v)
 tags=[]
 for j in I:
  if v[j]==3:
   tags.append('T'+str(j))
   A.append([int(u[j]==5) for u in R]);b.append(3)
  if v[j]:
   tags.append('F'+str(j))
   A.append([u[j] for u in R]);b.append(270*v[j])
 # A row with |u|=1 is reinserted to meet the total first moment 2970.
 # The same number of slots is available, so zeros fill total minus support.
 # On the fixed old colour at most 110 rows with |u|=5 by the factorial bound.
 return ids,R,A,b,c,tags

programs=[{}, {2:F(1,4),3:F(7,5)}, {2:F(2,3)}, {2:F(1,3),3:F(2)}, {2:F(29,66),3:F(2)}]
def rate(t,a):return programs[t].get(a,F(1))
def obj(v,u,t):
 return cost(u)+(1 if sum(u)==5 else -1)*sum(fac(x)*rate(t,a) for x,a in zip(u,v) if x<5)
def proof(v,t,p,y):
 ids,R,A,b,c,tags=extended(v)
 z=list(map(F,y));m=len(ids)
 assert len(z)==len(b) and all(u<=0 for u in z[m:])
 x=[F(p.get(''.join(map(str,u)),0)) for u in R]
 assert sum(t>0 for t in x)==len(p) and min(x)>=0
 for i,r in enumerate(A):
  left=sum(a*t for a,t in zip(r,x))
  assert left==b[i] or (i>=m and left<b[i])
 tight=0
 for j,u in enumerate(R):
  h=sum(z[i]*A[i][j] for i in range(len(A)))
  assert h<=obj(v,u,t)
  tight+=h==obj(v,u,t)
 W=sum(xi*obj(v,u,t) for xi,u in zip(x,R))
 assert W==sum(t*r for t,r in zip(z,b))
 before=sum(t*r for t,r in zip(z[:m],b))
 base=sum(xi*cost(u) for xi,u in zip(x,R))
 return W,tight,before,W-before,base
def load():
 data=json.loads(Path(__file__).with_name('duals.json').read_text())
 assert len(data)==36
 for v,row in zip(profiles(),data,strict=True):
  assert list(v)==row['v'] and len(row['py'])==len(programs)
  yield v,[(*proof(v,t,p,y),p,y) for t,(p,y) in enumerate(row['py'])]
def support(v):return 5-v.count(0)
def assess(rows,h,t):
 vals=sorted((d[t][0],v) for v,d in rows if support(v)<=h and max(v)<10)
 ten=rows[0][1][t][0]
 return vals[0][0],ten,min(h*vals[0][0],ten+(h-1)*vals[0][0]) if h>2 else h*vals[0][0]

def witnesses():
 ex=[
 ((0,0,0,2,9),{'00005': '212/3', '00011': '920/3', '00012': '20/3', '00032': '20/3'}, F(2120,3),40),
 ((2,2,2,2,3),{'00004': '5/2', '00013': '10/3', '00030': '20/3', '00102': '5', '00300': '20/3', '01112': '15/2', '03000': '10/3', '03001': '10/3', '10112': '15/2', '11012': '15/2', '11102': '15/2', '11111': '65', '20000': '10', '30001': '10/3'},F(360),-160)]
 for v,p,B,d in ex:
  ids,R,A,b,c,tags=extended(v)
  x=[F(p.get(''.join(map(str,u)),0)) for u in R]
  assert min(x)>=0 and sum(t>0 for t in x)==len(p)
  for i,r in enumerate(A):
   l=sum(a*t for a,t in zip(r,x))
   assert l==b[i] or (i>=len(ids) and l<=b[i])
  assert sum(a*t for a,t in zip(c,x))==B
  for w in range(12):
   r=sum(t*(1 if sum(u)==5 else -1)*sum(fac(a) for a,m in zip(u,v) if a<5 and m==w) for t,u in zip(x,R))
   assert r==(d if w==2 else 0)
  assert support(v)*(B+d*F(29,66))==F(47800,33)
 return ex

def run():
 witnesses()
 R=list(load());assert len(R)==36
 for t in range(len(programs)):
  assert all(rate(t,i)>=0 for i in range(12))
  print('program',t,'row minima, exceptional fee and total lower bound')
  for h in range(2,6):print(h,assess(R,h,t))
 for h,g in [(2,F(220,3)),(3,F(92)),(4,F(98)),(5,F(230,3))]:
  assert assess(R,h,2 if h==2 else 3)[2]==20*g
 assert min(support(v)*d[4][0] for v,d in R[1:])==F(47800,33)
 print('PASS 180 exact optima')
if __name__=='__main__':
 if not __debug__:raise RuntimeError('Enable Python assertions')
 run()
