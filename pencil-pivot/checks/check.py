from itertools import permutations
M=[p for p in permutations(range(8)) if all(p[x]!=x and p[p[x]]==x for x in range(8))]
def turn(p,q):
 return tuple(x if x in (q,p[q]) else p[x] for x in range(8))
def conj(f,m):return tuple(f[m[f[x]]] for x in range(8))
count=0
for p in M:
 f=turn(p,0)
 for m in M:
  for z in range(8):
   assert conj(f,turn(conj(f,m),f[z]))==turn(m,z)
   count+=1
print(count,'conjugacy identities')
