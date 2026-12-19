from itertools import permutations
count=0
for p in permutations(range(8)):
 if any(x==y for x,y in enumerate(p)):continue
 if all(p[y]==x for x,y in enumerate(p) if x and y):
  assert all(p[y]==x for x,y in enumerate(p))
  count+=1
assert count==105
print(count,'matchings with point zero exempt from local reversal')
