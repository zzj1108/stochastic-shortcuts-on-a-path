from validate import *
def terms(t):
 p,q,r,s=t
 return [(a,(p*a+q*c)%7,c,(r*a+s*c)%7) for a,c in product(range(7),repeat=2) if a or c]
def good(t):
 p,q,r,s=t
 return ((p-s)**2+4*q*r)%7 in (3,5,6) and (p*s-(q-3)*(r-1))%7!=0
planes=[t for t in product(range(7),repeat=4) if good(t)]
assert len(planes)==721
def mask(m):
 return sum(1<<(7*c+proj(c,m)) for c in range(16))
def obs(a,b):return sum(1<<v for v in {a,b}|G[a]|G[b])
def match(allowed):
 d={}
 def aug(k,seen):
  for i in allowed[k]:
   if i in seen:continue
   seen.add(i)
   if i not in d or aug(d[i],seen):d[i]=k;return True
  return False
 for k in range(48):
  seen=set()
  if not aug(k,seen):
   left={k}|{d[i] for i in seen}
   assert len({j for x in left for j in allowed[x]})<len(left)
   return None,sum(1<<j for j in left)
 return d,None
def trial(P,M):
 return match([[i for i,v in enumerate(M) if not obs(a,b)&v] for a,b in P])
def trans(y,w):return tuple((x+z)%7 for x,z in zip(O(0,y),w))
if __name__=='__main__':
 from collections import Counter
 cert=open("proofs.txt","w")
 hist=Counter();sizes=Counter()
 for t in planes:
  for y in range(7):
   P=[(a,b) for j,a,b in seed if y==j]
   M=[mask(trans(y,w)) for w in terms(t)]
   N=[obs(a,b) for a,b in P]
   d,h=match([[i for i,v in enumerate(M) if not u&v] for u in N])
   if h:
    print(*t,y,h,file=cert)
    hist[y]+=1;sizes[h.bit_count()]+=1;break
  else:raise ValueError(t)
 print(hist,sizes)
