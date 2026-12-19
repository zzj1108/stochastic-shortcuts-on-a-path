from itertools import combinations
from planes import *
data=[tuple(map(int,l.split())) for l in open('newseed.txt')]
from collections import Counter
s=Counter();ok=[]
for t in planes:
 for y in range(7):
  A=[obs(a,b) for j,a,b,*_ in data if j==y]
  M=[mask(trans(y,w)) for w in terms(t)]
  d,h=match([[j for j,v in enumerate(M) if not u&v] for u in A])
  if h:s[y]+=1;break
 else:ok.append(t)
print(s,ok)
assert ok==[(0,1,2,2)]
for j,a,b,*_ in data:
 for x in range(7):
  e=shift(a,x),shift(b,x)
  if 0 in e:
   opts=[tuple((r+s)%7 for r,s in zip(O(x,j),w)) for w in terms(ok[0])]
   hits=[q for q in opts if not mask(q)&obs(*e)]
   if len(hits)==1:print(e,x,j,hits)
