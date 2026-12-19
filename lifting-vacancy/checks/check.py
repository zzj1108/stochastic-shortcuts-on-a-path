P=[(1,a,b) for a in range(7) for b in range(7)]+[(0,1,b) for b in range(7)]+[(0,0,1)]
L=[frozenset(p for p in P if sum(a*b for a,b in zip(p,v))%7==0) for v in P]
n=0
for B in L:
 for y in B:
  Q=set(P)-set().union(*(E-{y} for E in L if E!=B and y in E))
  assert Q==B and all(len(Q&E)==1 for E in L if E!=B)
  n+=1
print(n,'pointed deletions in PG(2,7)')
