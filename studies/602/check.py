"""Exact integral certificates. No solver or Lean installation is required."""
from collections import Counter
from itertools import combinations,combinations_with_replacement,product,permutations
from pathlib import Path
import csv
I=range(5)
pairs=list(combinations(I,2))
def orbit(u):
 o=set()
 for p in permutations(I):
  y=[None]*5
  for i in I:y[p[i]]=p[u[i]]
  o.add(tuple(y))
 return tuple(sorted(o))
def allowed(x):
 return len(set(x))>1 and all(x[i]!=x[l] or x[i] in (i,l) for i,l in pairs)
def atlas():
 left={x for x in product(I,repeat=5) if allowed(x)}
 while left:
  u=min(left);o=orbit(u)
  assert set(o)<=left
  left.difference_update(o)
  yield o
O=list(atlas())
A={3:9,4:4,6:1,10:2,12:8,13:26,14:15}
B={5:6,6:4,9:15,10:3,12:19,13:35,14:10}
def block(i,dense):
 a=[2+(i==j) for j in I] if dense else [[10,1,0,0,0],[1,10,0,0,0]][i] if i<2 else [11*(i==j) for j in I]
 C=Counter()
 if dense:
  C[(1,)*5]=60
  for j in I:
   C[tuple(5*int(j==k) for k in I)]=2
   if j!=i:C[tuple(1+int(k==i)-int(k==j) for k in I)]=10
 else:
  C[tuple(5*int(i==k) for k in I)]=60 if i<2 else 110
  if i<2:C[tuple(4*int(i==k)+int(1-i==k) for k in I)]=50
 assert sum(C.values())==110
 for j in I:
  assert sum(x[j]*m for x,m in C.items())==50*a[j]
  for k in I:
   assert sum(x[j]*(x[k]-int(j==k))*m for x,m in C.items())==20*a[j]*(a[k]-int(j==k))
 return a,C
def full(w):
 dense=w is not None
 b=[block(i,dense) for i in I]
 T=[a for a,c in b]
 assert all(sum(r)==11 and min(r)>=0 for r in T+list(zip(*T)))
 C=Counter()
 if dense:
  for j in I:C[(j,)*5]=80
  for s,t in w.items():
   for x in O[s]:C[x]+=t
 else:
  for j,k in product(range(2),repeat=2):C[(j,k,2,3,4)]=20*T[0][j]*T[1][k]
 assert sum(C.values())==2420 and min(C.values())>0
 for i in I:
  for j in I:
   assert sum(m for x,m in C.items() if x[i]==j)==220*T[i][j]
 for i,l in pairs:
  for j,k in product(I,repeat=2):
   assert sum(m for x,m in C.items() if x[i]==j and x[l]==k)==20*T[i][j]*T[l][k]
 D=Counter()
 for a,c in b:D.update(c)
 for x,m in C.items():D[tuple(x.count(k) for k in I)]+=m
 assert sum(D.values())==2970
 mono=[D[tuple(5*int(i==j) for i in I)] for j in I]
 assert mono==([90]*5 if dense else [60,60,110,110,110])
 for i,j in product(I,repeat=2):
  assert sum(m*x[i]*(x[j]-int(i==j)) for x,m in D.items())==220*(11-int(i==j))
 for j in I:assert sum(m*x[j] for x,m in D.items())==2970
 return C,D
def marginal(v,g):
 R={tuple(I):g}
 for i,l in pairs:R[(i,l)]=20*v[i]*v[l]-g
 for i in I:R[(i,)]=20*v[i]**2+3*g
 R[()]=2420-sum(R.values())
 assert all(t>=0 for t in R.values())
 assert R[()]==10*sum(x*(11-x) for x in v)-6*g
 for i in I:assert sum(t for k,t in R.items() if i in k)==220*v[i]
 for i,l in pairs:assert sum(t for k,t in R.items() if i in k and l in k)==20*v[i]*v[l]
 return R
def profiles():
 for v in combinations_with_replacement(range(12),5):
  if sum(v)!=11:continue
  d=sum(x*(11-x) for x in v)
  g=min(20*v[i]*v[l] for i,l in pairs)
  for y in range(g+1):marginal(v,y)
  assert max(v)==11 or d-g>=16
  assert d-g!=16 or v==(2,2,2,2,3)
  yield v,d,g,d-g
def audit():
 P=list(profiles())
 assert len(P)==37 and len(O)==16 and sum(map(len,O))==sum(allowed(x) for x in product(I,repeat=5))
 assert min(t[-1] for t in P if max(t[0])!=11)==16
 for w,z in [(None,None),(A,0),(B,360)]:
  C,D=full(w)
  if z!=None:assert sum(m for x,m in C.items() if len(set(x))==3)==z
  print('Joint model',z,'rows',sum(C.values()),'patterns',len(C),'counts',sorted(Counter({t:sum(m for x,m in C.items() if len(set(x))==t) for t in range(1,6)}).items()))
 print('Verified all',len(P),'profiles and',sum(g+1 for v,d,g,c in P),'column counts, 3 simultaneous integer models, 16 full orbits. No graph asserted.')
def records():
 for n,w in enumerate([None,A,B]):
  for x,m in sorted(full(w)[0].items()):yield (n,''.join(map(str,x)),m)
def emit(file):
 with open(file,'w',newline='')as f:
  w=csv.writer(f);w.writerow(('model','tuple','multiplicity'));w.writerows(records())
if __name__=='__main__':
 if not __debug__:raise RuntimeError('Please enable Python assertions')
 audit()
 f=Path(__file__).with_name('witnesses.csv')
 assert list(csv.reader(f.open()))[1:]==[list(map(str,r)) for r in records()]
