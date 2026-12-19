from itertools import permutations,combinations
M=[p for p in permutations(range(8)) if all(p[x]!=x and p[p[x]]==x for x in range(8))]
from collections import Counter
c=Counter(sum(x!=y for x,y in zip(a,b)) for a,b in combinations(M,2))
assert min(c)==4 and len(M)==105
print(sorted(c.items()))
