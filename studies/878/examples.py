"""Local host tests. All rows and columns are coded independently, modulo five
only on 0..4. This checks prescribed edges and link records, not a completion."""
from collections import defaultdict, Counter
from itertools import combinations, product, permutations
if not __debug__:raise RuntimeError('Enable assertions')

def ring(c):
    return list(zip(c,c[1:]+c[:1]))
def cross():
    for i in range(5):
        for u,v in [((4,i),(0,(i+1)%5)),((0,i),(1,(i+1)%5)),((1,i),(4,(i+2)%5))]:
            yield u,v
            yield u[::-1],v[::-1]
def short(edges):
    g=defaultdict(set)
    def add(u,v):
        g[u].add(v)
        g[v].add(u)
    for p,q in list(cross())+edges:
        add(p,q)
        for i,j in [p,q]:
            add((i,j),('r',i))
            add((i,j),('c',j))
    return {3 if q in g[p] else 4 for p,q in combinations(g,2)
            if len(g[p]&g[q])>int(q not in g[p])}
assert not short([])
def tight(k,mode,r=5,x=5):
    def flip(i):return -i%5 if i<5 else i
    def cell(i,j):
        if mode==1:return flip(j),flip(i)
        if mode==2:return j,i
        return i,j
    e=[]
    for i,v in [(2,[x,4,0]+list(range(1,k+1))), (r,list(range(k,5))+[x])]:
        for u,w in ring(v):e.append((cell(1,u),cell(i,w)))
    return e
for k in (1,2,3):
    assert not short(tight(k,0))
    for h in (1,2,3):
        bad=short(tight(k,0)+tight(h,1))
        assert bad
        print('opposite exits',k,h,'shortest obstruction',min(bad))
        if k==1 or h==1:
            for r,x in product([5,6],repeat=2):
                assert short(tight(k,0)+tight(h,2,r,x))
# Sole external line with one cycle of length six. Its positions
# are the four nonzero indices and the external columns 5,6.
six=0
for rest in permutations([2,3,4,5,6]):
    p=ring([1]+list(rest))
    if (1,2) not in p or (3,4) not in p:continue
    links=[((5,i),(4,j))for i,j in p]+[((5,j),(1,i))for i,j in p]
    assert short(links)
    six+=1
print('single six-cycles contradicted',six)
assert six==6
# Two length-four links via an external row.
res=ring([2,3,4,5])
assert 3 in short([((1,i),(5,j))for i,j in res]+[((5,i),(4,j))for i,j in res])
# Tight exit at 3, and a five-cycle on the opposite two links.
p=set(ring([4,0,1,2,3,5]))
assert max(len(p&set(ring([4,0,1,y,z])))for y in [5,6]
           for z in [2,3,5,6,7]if z!=y)==3
# Enumerate both halves directly. For w<=38, after reserving
# 10+14+14+10+12 darts, an inner row has at most 16.
def optional(v):return v==0 or v>=3
def halves(m):
    for a in range(4,13):
        for z,e in product(range(9),repeat=2):
            if not optional(z) or not optional(e):continue
            d=a+m+z+e
            if d<10 or d>16 or d%2:continue
            if not z+e and a!=m:continue
            yield a,z,e,d
profiles=Counter()
remaining=[]
for w in (36,37,38):
    for m in range(4,13):
        for (a,z,e,d),(b,y,f,r) in product(halves(m),repeat=2):
            if d+r<22 or d+r>2*w-50:continue
            for s,t in product((14,16,18,20),repeat=2):
                E=2*w-10-d-r-s-t
                if E<12:continue
                g,h=s-5-a-y,t-5-b-z
                if g<3 or h<3 or E<e+f+g+h:continue
                if not optional((E-e-f-g-h)//2):continue
                if E==12 and any(v%3 for v in (e,f,g,h)):continue
                if s==14 and a+g!=9 or t==14 and b+h!=9:continue
                profiles[w]+=1
                if t<16 or s==14 and a<5:continue
                remaining.append((w,s,t,d,r,E,a,b,m,z,y,e,f,g,h))
print('profiles by weight before orienting',sorted(profiles.items()))
for row in remaining:print('normalized',*row)
assert len(remaining)==3
assert all((s==14 and t==16 and w==38) and
           ((E,a,g,h)==(14,5,4,7)or(E,a,d,r)==(12,6,14,10))
           for w,s,t,d,r,E,a,b,m,z,y,e,f,g,h in remaining)
print('after the two local tests',0)
