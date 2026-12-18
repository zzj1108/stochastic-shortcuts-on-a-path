"""Independent integer checks. No Lean output is read here."""
from fractions import Fraction as Q
from collections import deque
from itertools import combinations

def bfs(n,chords):
    adj=[[] for _ in range(n)]
    for a,b in [(i,i+1) for i in range(n-1)]+list(chords):
        adj[a].append(b)
        adj[b].append(a)
    total=0
    for a in range(n):
        d=[-1]*n
        q=deque([a])
        d[a]=0
        while q:
            i=q.popleft()
            for j in adj[i]:
                if d[j]<0:
                    d[j]=d[i]+1
                    q.append(j)
        total+=sum(d)
    return total

def one(n,a,b):
    assert 0<=a<a+1<b<n
    L,R,c=a,n-1-b,b-a+1
    F=c*c//4
    U,V=L*(L+1)//2,R*(R+1)//2
    return (c*F+(L**3-L+R**3-R)//3
            +2*(c*(U+V)+(L+R)*F+U*R+L*V+L*R))

def choices(n):
    return ((a,b) for a in range(n-2) for b in range(a+2,n))
for n in range(3,21):
    for e in choices(n):
        assert one(n,*e)==bfs(n,[e])
print('Cycle and tails checked against BFS for every chord on n = 3,...,20.')
n=1000
winners=[]
opt=n**3
count=0
for e in choices(n):
    count+=1
    d=one(n,*e)
    if d<opt:
        opt=d
        winners=[]
    if d==opt:winners.append(e)
assert count==(n-1)*(n-2)//2
assert all(bfs(n,[e])==opt for e in winners)
print('n, legal chords, ordered sum, minimizers:',n,count,opt,winners)
print('Minimum scaled distance at s=1:',Q(opt,n**3))
a,b=winners[0],(100,900)
x,y=Q(2,3),Q(1,3)
F0=(n**3-n)//3
F1=one(n,*a)
F2=one(n,*b)
F12=bfs(n,[a,b])
J=((1-x)*(1-y)*F0+x*(1-y)*F1+(1-x)*y*F2+x*y*F12)/n**3
assert J>=Q(opt,n**3)+x*y/75
print('Pair',a,b,'mean',J,'gap',J-Q(opt,n**3),'guaranteed',x*y/75)
