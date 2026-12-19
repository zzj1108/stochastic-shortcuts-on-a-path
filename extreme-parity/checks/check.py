from itertools import combinations_with_replacement as rows
for d in range(58):
 assert d*(d+7)-14*8*d+48*57==(d-48)*(d-57)
allowed=[r for r in range(9) if (r-6)*(r-8)==0]
sums=sorted(set(map(sum,rows(allowed,8))))
assert 55 not in sums
print(sums)
