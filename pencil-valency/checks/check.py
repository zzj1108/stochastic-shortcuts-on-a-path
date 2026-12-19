from collections import Counter
from itertools import combinations
# All two-line deletions in PG(2,7). A consistency check only.
P=[(1,a,b) for a in range(7) for b in range(7)]+[(0,1,b) for b in range(7)]+[(0,0,1)]
L=[frozenset(p for p in P if sum(a*b for a,b in zip(p,v))%7==0) for v in P]
for A,B in combinations(L,2):
 D=[E for E in L if E not in (A,B)]
 m=Counter(p for E in D for p in E)
 assert Counter(m.values())=={6:1,7:14,8:42}
 Q={p for p in P if m[p]==7}
 p=min(Q)
 T=set().union(*(Q&E for E in D if p in E))-{p}
 U=Q-T
 X={i for i in P if m[i]==6}
 assert {frozenset(X|T),frozenset(X|U)}=={A,B}
 assert all(len(E&T)==len(E&U)==1 for E in D if not E&X)
print(57*56//2,'pairs reconstructed in PG(2,7)')
