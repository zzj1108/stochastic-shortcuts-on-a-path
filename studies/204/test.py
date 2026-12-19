from model import *
from collections import Counter
hist=Counter()
for a,b in E:
 F={a,b}|G[a]|G[b]
 assert len(F)==16
 hist[sum(u in F for u in range(7))]+=1
assert sum(a==0 or b==0 for a,b in E)==42
print(len(E),sorted(hist.items()))
