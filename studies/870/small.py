"""Optional control. Exhaust every eligible mask in a degree seven Moore graph.
Run next to graphs.py with assertions enabled. No degree 57 conclusion uses it.
"""
from graphs import audit
from itertools import combinations
from collections import Counter
if not __debug__: raise RuntimeError("Enable assertions")
# Two families of five pentagons with slopes in Z/5Z.
G={i:set()for i in range(50)}
def edge(i,j):
 G[i].add(j);G[j].add(i)
for i in range(5):
 for a in range(5):
  edge(5*i+a,5*i+(a+1)%5)
  edge(25+5*i+a,25+5*i+(a+2)%5)
  for j in range(5):
   edge(i*5+a,25+5*j+(i*j+a)%5)
for v in G:
 assert len(G[v])==7
 for u in G:
  if u!=v:assert len(G[v]&G[u])==(0 if u in G[v]else 1)
sets=audit(G)
assert len(sets)==525
print('degree 7 host, copies',len(sets))
c=Counter()
for root in G:
 P=G[root]
 d={a:G[a]-{root} for a in P}
 lab={y:a for a in P for y in d[a]}
 matches={(y,i):next(iter(G[y]&d[i])) for y in lab for i in P-{lab[y]}}
 through=[f for f in sets if root in f]
 for b in range(1,6):
  for v in combinations(P,b):
   H=P-set(v)
   found=set()
   for U in H:
    L={}
    for y in d[U]:
     A={matches[y,i]for i in v}
     D=set.union(*(G[t]for t in A))|A
     Y={J:{z for z in d[J]if all(matches[z,i] not in D for i in v)} for J in H-{U}}
     for V in Y:
      good={z for z in Y[V] if all(any(all(matches[z,i]!=matches[w,i]for i in v)for w in Y[J])for J in H-{U,V})}
      assert matches[y,V] in good
      if len(good)>1:
       assert sum(len(Y[j])>1 for j in Y)>=b+1
       c[b,'ambiguous']+=1
      else:L[y,V]=next(iter(good))
    for p,q in combinations(d[U],2):
     for V in H-{U}:
      if (p,V) in L and (q,V) in L:
       r,s=L[p,V],L[q,V]
       for h in v:
        if matches[p,h]==matches[s,h] and matches[q,h]==matches[r,h]:
         f=frozenset([root,h,U,V,p,q,r,s,matches[p,h],matches[q,h]])
         assert f in sets
         found.add(f)
   eligible={f for f in through if len(f.intersection(v))==1}
   assert found==(eligible if b>=3 else set())
   c[b,'eligible']+=len(eligible)
   c[b,'detected']+=len(found)
   c[b,'tested']+=1
print('b masks eligible rooted_detections ambiguous_directed_rows')
for b in range(1,6):
 print(b,c[b,'tested'],c[b,'eligible'],c[b,'detected'],c[b,'ambiguous'])
