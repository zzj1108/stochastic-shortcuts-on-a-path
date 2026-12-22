from fractions import Fraction as F
from itertools import product, combinations_with_replacement
from math import ceil, prod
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
def dual(v,y):
 ids,R,A,b,c=model(v)
 x=[F(0)]*len(ids)
 for (i,z) in enumerate(y):x[i]=F(z)
 assert len(y)==len(ids)
 for k,u in enumerate(R):assert sum(x[i]*A[i][k] for i in range(len(x)))<=c[k]
 return sum(t*r for t,r in zip(x,b))
def primal(v,p):
 ids,R,A,b,c=model(v)
 t={tuple(map(int,u)):F(w) for u,w in p.items()}
 assert all(u in R and g>0 for u,g in t.items())
 for j,k in ids:assert sum(cf(u,j,k)*g for u,g in t.items())==20*cf(v,j,k)
 return sum(cost(u)*g for u,g in t.items())
def profiles():
 for v in combinations_with_replacement(range(12),5):
  if sum(v)==11 and max(v)<11:yield v
def prove():
 data=json.loads(Path(__file__).with_name('duals.json').read_text())
 assert len(data)==36
 for v,(p,y) in zip(profiles(),data,strict=True):
  r=dual(v,y)
  assert primal(v,p)==r
  n=sum(a>0 for a in v)
  assert r*n>=800
  yield v,r,p,y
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
def stronger(v,p,y):
 ids,R,A,b,c,tags=extended(v)
 z=list(map(F,y))
 assert len(z)==len(b) and all(u<=0 for u in z[len(ids):])
 x=[F(p.get(''.join(map(str,u)),0)) for u in R]
 assert sum(t>0 for t in x)==len(p) and min(x)>=0
 for i,r in enumerate(A):
  left=sum(a*t for a,t in zip(r,x))
  assert left==b[i] or (i>=len(ids) and left<b[i])
 for j in range(len(R)):assert sum(z[i]*A[i][j] for i in range(len(A)))<=c[j]
 W=sum(p*q for p,q in zip(x,c))
 assert W==sum(a*t for a,t in zip(z,b))
 return W
def full():
 a=list(prove())
 data=json.loads(Path(__file__).with_name('plus.json').read_text())
 for (v,r,p,y),(P,Y) in zip(a,data,strict=True):
  t=stronger(v,P,Y)
  assert t>=r
  yield v,r,p,y,t,P,Y
if __name__=='__main__':
 if not __debug__:raise RuntimeError('Please enable Python assertions')
 rows=list(prove());q=list(full());print('strict improvements',sum(w[1]<w[4] for w in q))
 for n in range(2,6):
  print(n,min((r,v) for v,r,p,y in rows if v.count(0)==5-n))
 print('Verified rational primal and dual witnesses for all',len(rows),'split profiles.')
