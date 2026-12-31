"""Optional control on the 50-vertex degree-seven graph, independent of the main proofs.

Vertices in one family form pentagons, those in the other form pentagrams.
Test the Moore conditions directly. At every root compare the transposition
identity with an enumeration of rooted copies. Also enumerate every choice
of two visible branches and compare the two ways of counting false cells.

The expected output is Counter({(105, 0, 1260): 50}). The three entries are
copies through the root, transpositions in the four-letter path permutations,
and the sum of false candidates over the 21 visible branch pairs.
"""
if not __debug__:raise RuntimeError('Enable assertions')
from itertools import combinations,product
from collections import Counter
from math import comb
V=set(product(range(2),range(5),range(5)))
G={x:set()for x in V}
def join(a,b):G[a].add(b);G[b].add(a)
for a,i,j in V:
 join((a,i,j),(a,i,(j+1+a)%5))
 if not a:
  for k in range(5):join((a,i,j),(1,k,(i*k+j)%5))
assert all(len(G[x])==7 for x in V)
assert all(len(G[x]&G[y])==int(x not in G[y])for x,y in combinations(V,2))
def common(x,y):
 z,=G[x]&G[y];return z
def rooted(o):
 R=G[o]
 L={x:i for i in R for x in G[i]-{o}}
 Y=set(L)
 P={(x,i):common(x,i)for x,i in product(Y,R)if i!=L[x]}
 roots=set()
 for i,j,l in combinations(R,3):
  for x,y in combinations(G[i]-{o},2):
   if P[x,j] in G[P[y,l]] and P[y,j] in G[P[x,l]]:
    S=frozenset([o,i,j,l,x,y,P[x,j],P[x,l],P[y,j],P[y,l]])
    assert all(len(G[u]&S)==3 for u in S)
    roots.add(S)
 swaps=0;ev=0;allF=Counter()
 for y,z in combinations(Y,2):
  if L[y]==L[z] or z in G[y]:continue
  ev+=1
  T=R-{L[y],L[z],L[common(y,z)]}
  pi={i:L[common(P[y,i],z)] for i in T}
  assert set(pi.values())==T and all(i!=pi[i]and P[y,i] in G[P[z,pi[i]]]for i in T)
  swaps+=sum(pi[pi[i]]==i for i in T)//2
  for i,j in combinations(T,2):
   if pi[i]!=j and pi[j]!=i:allF[frozenset((i,j))]+=1
 assert swaps+3*len(roots)==comb(6,2)*comb(7,2)
 assert ev==630
 for B in combinations(R,2):
  B=set(B)
  T={x:{y for y in G[x]&Y if L[x]in B or L[y]in B}for x in Y}
  F=sum(1 for y,z in combinations(Y,2)if L[y]!=L[z]and not B&{L[y],L[z]} and not T[y]&T[z] and not any(T[a]&T[z]for a in T[y]))-6*10
  assert F==allF[frozenset(B)]
 return len(roots),swaps,sum(allF.values())
print(Counter(rooted(o)for o in V))
