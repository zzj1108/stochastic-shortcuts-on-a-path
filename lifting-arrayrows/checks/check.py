from itertools import combinations_with_replacement
# Descending deficits are nonnegative and sum to zero.
hits=[a for a in combinations_with_replacement(range(8),7) if sum(a)==49]
assert hits==[(7,)*7]
print(hits)
