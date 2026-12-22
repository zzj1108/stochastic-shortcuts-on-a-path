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

def score(p):
 B=R=F(0)
 for key,x in p.items():
  v=tuple(map(int,key));k=cost(v)*F(x)
  B+=k
  if sum(v)<5:R+=k
 return B,R
def value(p,a):
 b,r=score(p)
 return b-a*r
def point(v,a,p,y):
 ids,R,A,b,c,tags=extended(v)
 z=list(map(F,y))
 assert len(z)==len(b) and all(u<=0 for u in z[len(ids):])
 x=[F(p.get(''.join(map(str,u)),0)) for u in R]
 assert sum(t>0 for t in x)==len(p) and min(x)>=0
 for i,r in enumerate(A):
  left=sum(a*t for a,t in zip(r,x))
  assert left==b[i] or (i>=len(ids) and left<b[i])
 for j in range(len(R)):
  H=c[j]*(1-a if sum(R[j])<5 else 1)
  assert sum(z[i]*A[i][j] for i in range(len(A)))<=H
 W=value(p,a)
 assert W==sum(t*r for t,r in zip(z,b))
 return W
def parse(data):
 for v,d in zip(profiles(),data,strict=True):
  assert v==tuple(d['profile'])
  knots=list(map(F,d['at']));P=d['points'];Y=d['dual']
  assert len(knots)==len(P)+1==len(Y) and knots[0]==0 and knots[-1]==1
  vals=[]
  for i,p in enumerate(P):
   l,r=knots[i:i+2]
   assert l<r
   left=point(v,l,p,Y[i]);right=point(v,r,p,Y[i+1])
   if i:assert vals[-1]==left and score(P[i-1])[1]<score(p)[1]
   else:vals.append(left)
   vals.append(right)
  yield v,knots,P,Y,vals
def lookup(row,a):
 v,knots,P,Y,vals=row
 for p,l,r in zip(P,knots,knots[1:]):
  if l<=a<=r:return value(p,a)
 raise ValueError
def load():
 return list(parse(json.loads(Path(__file__).with_name('front.json').read_text())))
def h(v):return 5-v.count(0)
def limits(rows):
 q=F(1,4)
 valid=[row for row in rows if max(row[0])<=9]
 assert len(rows)==36 and len(valid)==35
 assert all(h(v)*lookup(row,q)>=1000 for row in valid for v in [row[0]])
 low=[r for r in valid if h(r[0])*lookup(r,q)==1000]
 assert len(low)==2
 assert any(h(r[0])==4 and any(score(p)==(250,0) for p in r[2]) for r in low)
 assert any(h(r[0])==5 and any(score(p)==(240,160) for p in r[2]) for r in low)
 return low
def best(rows):
 # finite candidates for the normalized lower envelope
 data=[(r,a,b,h(r[0])*B,h(r[0])*R) for r in rows for a,b,p in zip(r[1],r[1][1:],r[2]) for B,R in [score(p)]]
 cuts={z for r,a,b,B,R in data for z in (a,b)}
 for _,a,b,B,R in data:
  for _,c,d,C,S in data:
   if R!=S and max(a,c)<=(B-C)/(R-S)<=min(b,d):cuts.add((B-C)/(R-S))
 return max((min(h(r[0])*lookup(r,z) for r in rows)/(20-10*z),z) for z in cuts)
if __name__=='__main__':
 if not __debug__:raise RuntimeError('Enable Python assertions')
 rows=load();limits(rows);print('profiles',len(rows),'pieces',sum(len(r[2]) for r in rows))
 assert best(rows[1:])==(F(400,7),F(1,4))
 for k in range(2,6):
  group=[r for r in rows[1:] if h(r[0])==k]
  target={2:(F(64),F(0)),3:(F(1440,19),F(5,12)),4:(F(12832,173),F(99,136)),5:(F(288,5),F(3,14))}
  w=best(group)
  assert w==target[k]
  print(k,w)
 assert sum(len(r[2]) for r in rows)==153
 for m,upper in zip([510,518,521,522,525,530,535,550],[530,524,521,520,516,510,503,483]):
  assert min((3650-3*m)//4,(3650-4*m)//3)==upper
 assert [m for m in range(551) if max(3*m+4*(1042-m),4*m+3*(1042-m))<=3650]==list(range(518,525))
 print('PASS all rational primal-dual segments. Uniform optimum 400/7 at 1/4 for max width <= 9.')
