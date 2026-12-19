import itertools as it
def part(group,allowed):
 a,b,c=group
 for bs in it.permutations(b):
  if all(allowed(x,y) for x,y in zip(a,bs)):
   for cs in it.permutations(c):
    if all(allowed(x,z) and allowed(y,z) for x,y,z in zip(a,bs,cs)):
     yield tuple(zip(a,bs,cs))
def edges(p):return frozenset(tuple(sorted(e)) for t in p for e in it.combinations(t,2))
def good(i,j):return 2<abs(i-j)<19
def groups(m):return [[x for x in range(i,21,3) if (x%7 in [0,1,4])==m] for i in range(3)]
def pairs(m):
 ps=list(part(groups(m),good))
 return [(a,b) for a,b in it.combinations(ps,2) if not edges(a)&edges(b)]
from collections import Counter
pool=list(part(groups(0),good))
hist=Counter(len(edges(a)&edges(b)) for a,b in it.combinations(pool,2))
assert len(pool)==30 and sum(hist.values())==435 and min(hist)==1
print('Overlap histogram',sorted(hist.items()))
assert len(pairs(1))==1
print('Marked side has exactly one unordered compatible pair.')
