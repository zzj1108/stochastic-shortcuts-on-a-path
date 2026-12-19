import itertools as it
from collections import Counter
A=[1,2,3,4,0,6,5]
def cells(line):
 d=list(map(int,line.strip()))
 return [[(i,A.index(d[k+i]),d[k+7+i]) for i in range(7)] for k in range(0,70,14)]
def far(x,y):
 a,b,c=x;u,v,w=y
 return a!=u and b!=v and c!=w and a!=v and a!=w and u!=b and u!=c and A[b]!=w and A[v]!=c
def possible(S,T):
 return [[i for i,y in enumerate(T) if far(x,y)] for x in S]
def count(m):
 def dfs(i,s):
  if i==len(m):return 1
  return sum(dfs(i+1,s|{j}) for j in m[i] if j not in s)
 return dfs(0,set())
d=Counter();e=Counter()
for line in open('catalog.txt'):
 ps=cells(line)
 g={(i,j):count(possible(ps[i],ps[j])) for i,j in it.combinations(range(5),2)}
 d.update(g.values())
 e.update([sum(all(g[p] for p in it.combinations(t,2)) for t in it.combinations(range(5),3))])
print(d,e)
assert d=={0:310,2:10} and e=={0:32}
def hall(m):
 for b in range(1,128):
  cols=set(j for i,row in enumerate(m) if b>>i&1 for j in row)
  if len(cols)<b.bit_count():return b
 return 0
codes=[]
for line in open('catalog.txt'):
 ps=cells(line)
 codes.append([hall(possible(ps[i],ps[j])) for i,j in it.combinations(range(5),2)])
def digits(line):return str(list(map(int,line.strip())))
for code in codes:
 deg=[0]*5
 for (i,j),k in zip(it.combinations(range(5),2),code):
  if not k:deg[i]+=1;deg[j]+=1
 assert sorted(deg) in ([0]*5,[2]*5)
def loss(m):
 def aug(i,S):
  for j in m[i]:
   if j not in S:
    S.add(j)
    if j not in d or aug(d[j],S):d[j]=i;return True
  return False
 d={}
 return 7-sum(aug(i,set()) for i in range(7))
hist=Counter(sum(loss(possible(a,b)) for a,b in it.combinations(cells(line),2)) for line in open('catalog.txt'))
assert hist=={25:18,20:8,15:6}
print(hist)
