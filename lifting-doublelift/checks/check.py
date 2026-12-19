# Recover both traces from sevenfold points in a model plane.
from itertools import combinations
P=[(1,a,b) for a in range(7) for b in range(7)]+[(0,1,b) for b in range(7)]+[(0,0,1)]
L=[frozenset(p for p in P if sum(a*b for a,b in zip(p,v))%7==0) for v in P]
n=0
for A,B in combinations(L,2):
 D=[d for d in L if d not in (A,B)]
 got={frozenset(set(P)-set().union(*(d-{p} for d in D if p in d))) for p in A^B}
 assert got=={A,B}
 n+=1
print(n,'double deletions reconstructed')
