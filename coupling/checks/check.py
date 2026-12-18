from fractions import Fraction as Q
from itertools import combinations
from integration import cost
p=(Q(1,2),Q(1,3),Q(1,6))
u=((Q(1,5),Q(4,5)),)*3
# Two laws with the same one-dimensional marginals.
exclusive={():1-sum(p),**{(i,):x for i,x in enumerate(p)}}
overlap={():Q(1,3),(0,):Q(1,6),(0,1):Q(1,3),(2,):Q(1,6)}
for name,v in [('exclusive',exclusive),('overlap',overlap)]:
    assert sum(v.values())==1 and all(x>=0 for x in v.values())
    assert tuple(sum(x for s,x in v.items() if i in s) for i in range(3))==p
    X=sum(x*max(0,len(s)-1) for s,x in v.items())
    J=sum(x*cost(tuple(u[i] for i in s)) for s,x in v.items())
    assert X==sum(p)-1+v[()]
    assert J>=(1-sum(p))/3+sum(p)*Q(19526,100000)+X/30
    print(name,'X=',X,'J=',J)
