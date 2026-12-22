from collections import Counter
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json
assert __debug__
def fa(t):return t*(t-1)
def f(t):return 0 if t==5 else fa(t)
def basis(d,level):
 m=11-d
 return [2970,540*m,540*d,40*fa(m),40*fa(d),20*m*m,20*d*d,40*m*d,40*m*d]+([6600] if level==2 else [])
def rows(d,level):
 for x,y,p,q in product(range(6),repeat=4):
  n=5-x-y-p-q
  if n<0 or 3*max(p,q)>5*d or (x,y,p,q)>(y,x,q,p):continue
  for a in range(n+1 if level==2 else 1):
   for b in range(min(a,n-a)+1):
    c=n-a-b
    if level==2 and b<c:continue
    R=[a,b,c] if level==2 else []
    w=sum(map(f,R))+2*(level==1 and n==4)
    rhs=[1,x+y,p+q,fa(x)+fa(y),fa(p)+fa(q),x*y,p*q,x*p+y*q,x*q+y*p]+([sum(map(fa,R))] if level==2 else [])
    yield ''.join(map(str,[x,y,p,q]+R)),(rhs,f(x+p)+f(y+q)+w,f(x+q)+f(y+p)+w)
def dot(u,v):
 assert len(u)==len(v)
 return sum(x*y for x,y in zip(u,v))
def evalcase(d,level,u,v,Z):
 D=dict(rows(d,level));B=basis(d,level)
 Y=list(map(F,Z['y']));X={k:F(t)for k,t in Z['x'].items()}
 assert all(t>0 for t in X.values()) and len(X)<=len(B)
 for j,b in enumerate(B):assert sum(t*D[k][0][j] for k,t in X.items())==b
 slack={k:u*a+v*b-dot(r,Y)for k,(r,a,b)in D.items()}
 assert min(slack.values())==0 and all(slack[k]==0 for k in X)
 A=sum(t*D[k][1]for k,t in X.items())/20;C=sum(t*D[k][2]for k,t in X.items())/20
 assert (A*u+C*v)*20==dot(B,Y)
 return A,C,A*u+C*v,len(D),sum(t==0 for t in slack.values()),min(t for t in slack.values()if t>0)
def read():
 Z=json.loads(Path(__file__).with_name('duals.json').read_text())
 return {tuple(map(int,k.split())):v for k,v in Z.items()}
def chain(d,l,Z):
 Q={e[2:]:evalcase(*e,z)for e,z in Z.items()if e[:2]==(d,l)}
 P={t[:2]for t in Q.values()}
 P |= {(b,a)for a,b in P}
 P=sorted((a,b) for a,b in P if not any(x<=a and y<=b and (x,y)!=(a,b) for x,y in P))
 assert P[0][0]==P[-1][1]==0
 T=[]
 for a,b in P:
  while len(T)>=2:
   x,y=T[-2];r,s=T[-1]
   if (y-s)*(a-r)>(s-b)*(r-x):break
   T.pop()
  T.append((a,b))
 P=T
 edges=[]
 for (a,b),(x,y)in zip(P,P[1:]):
  s=(b-y)/(x-a)
  u,v=s.numerator,s.denominator
  assert u>0 and v>0 and (not edges or u*edges[-1][1]<v*edges[-1][0])
  k=(max(u,v),min(u,v))
  assert Q[k][2]==u*a+v*b==u*x+v*y
  edges.append((u,v,Q[k][2]))
 assert min(a+b for a,b in P)==Q[1,1][2]
 return P,edges,Q
if __name__=='__main__':
 Z=read()
 for d in range(1,6):
  for l in range(3):
   P,E,Q=chain(d,l,Z)
   V=Q[1,1][2]
   assert V==[[80,136,168,176,190],[F(284,3),F(416,3),168,F(560,3),200],[F(290,3),F(440,3),F(345,2),F(560,3),200]][l][d-1]
   print(d,l,V,[(str(a),str(b))for a,b in P],[(u,v)for u,v,_ in E])
 print('PASS',len(Z),'exact objectives and all fifteen lower boundaries')
