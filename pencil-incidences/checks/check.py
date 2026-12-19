from itertools import combinations_with_replacement
# Only multiplicities at least two cost pairs. Fill free slots by singletons.
best=0
for k in range(11):
 for a in combinations_with_replacement(range(2,6),k):
  if sum(x*(x-1) for x in a)<=20:best=max(best,sum(a)+24-k)
assert best==34 and 9*8//12==6
print(best,9*8//12)
