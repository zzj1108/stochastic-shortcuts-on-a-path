# Synthetic incidence test in PG(3,7). No Moore graph is assumed to exist.
from itertools import product,combinations
def norm(v):
 a=next(i for i in v if i)
 return tuple(i*pow(a,-1,7)%7 for i in v)
pts=[v for v in product(range(7),repeat=4) if next((i for i in v if i),0)==1]
def join(a,b):
 return frozenset([b]+[norm(tuple((x+k*y)%7 for x,y in zip(a,b))) for k in range(7)])
P={x for x in pts if x[0]==0}
lines={join(a,b) for a,b in combinations(P,2)}
assert len(pts)==400 and len(P)==len(lines)==57
assert set.union(set(),*lines)==P
assert all(len(a&b)==1 for a,b in combinations(lines,2))
assert len(set(pts)-P)+len(lines)==400
print('footprint, pair intersections and size verified')
