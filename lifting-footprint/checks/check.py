# Model test of the set inclusion in the final step.
from itertools import combinations
P=set(range(57))
blocks=[{0,*range(7*i+1,7*i+8)} for i in range(7)]
allowed=P-set().union(*(B-{0} for B in blocks))
assert len(allowed)==8
assert len(list(combinations(allowed,8)))==1
print('unique candidate', sorted(allowed))
