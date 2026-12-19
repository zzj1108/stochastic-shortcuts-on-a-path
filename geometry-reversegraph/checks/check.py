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
def dot(a,b):
 return sum(x*y for x,y in zip(a,b))%7
planes=[frozenset(p for p in pts if not dot(p,a)) for a in pts]
forward={(i,l) for i,d in enumerate(planes) for l in lines if l<=d}
reverse={(i,l) for l in lines for i,d in enumerate(planes) if all(x in d for x in l)}
assert forward==reverse and len(forward)==456
print(len(reverse))
