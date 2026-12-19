from validate import *
from collections import Counter
data=[tuple(map(int,l.split())) for l in open('newseed.txt')]
allE=set();allM=set();S=[[] for _ in V]
for x,y in product(range(7),repeat=2):
 p=O(x,y);group=[p];used=set()
 for j,u,v,a,b,c,d in data:
  if j!=y:continue
  assert b==c and d==(2*a+2*c)%7
  m=tuple((r+s)%7 for r,s in zip(p,(a,b,c,d)))
  assert all(inv(m,k) for k in group)
  group.append(m)
  e=(shift(u,x),shift(v,x))
  assert not used.intersection(e)
  used.update(e)
  assert not ({7*i+proj(i,m) for i in range(16)} & (set(e)|G[e[0]]|G[e[1]]))
  allE.add(e)
  for i in e:S[i].append(m)
 assert len(group)==49 and len(used)==96 and not used&{7*i+proj(i,p) for i in range(16)}
 allM.update(group)
assert allE==set(E) and len(allM)==2401
def diagnostics(L):
 one=tuple(sum(m[i] for m in L)%7 for i in range(4))
 two=tuple(sum(m[i]*m[j] for m in L)%7 for i in range(4) for j in range(i,4))
 return one,two
R=[diagnostics(T) for T in S]
print(R[0])
print(Counter((not any(a),not any(b)) for a,b in R))
assert Counter((not any(a),not any(b)) for a,b in R)=={(False,False):105,(True,False):7}
