from validate import *
from collections import Counter
def span(p,q,r,s):
 return [(a,(a*p+b*q)%7,b,(a*r+b*s)%7) for a,b in product(range(7),repeat=2) if a or b]
expected=set()
for t in product(range(7),repeat=4):
 if all(inv(m) and not (m[1]==3*m[2]%7 and m[0]==m[3]) for m in span(*t)):expected.add(t)
count=Counter()
for l in open('proofs.txt'):
 p,q,r,s,y,h=map(int,l.split())
 expected.remove((p,q,r,s))
 assert 0<h<1<<48 and 0<=y<7
 count[y]+=1
 U=[{a,b}|G[a]|G[b] for j,a,b in seed if j==y]
 hits=0
 for m in span(p,q,r,s):
  t=tuple(x+z for x,z in zip(m,O(0,y)))
  B={7*c+proj(c,t) for c in range(16)}
  hits+=any(not(B&U[i]) for i in range(48) if h>>i&1)
 assert hits<h.bit_count()
assert not expected
print('All deficiencies valid',count)
