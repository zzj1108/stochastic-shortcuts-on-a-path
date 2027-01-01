"""Partial matching charts. Local consistency is not a completion claim."""
from itertools import combinations,permutations,product
from collections import defaultdict,Counter
if not __debug__:raise RuntimeError("Enable assertions")
def link(g,a,b):
    g[a].add(b)
    g[b].add(a)
def girth(g):
    for a,b in combinations(g,2):
        assert len(g[a]&g[b]) <= int(b not in g[a])
def petersen(g):
    found=set()
    for x in g:
        for a,b,c in combinations(g[x],3):
            for w in g[a]-{x}:
                track=[w]
                for branch in [b,c,a,b,c,a]:
                    t=g[track[-1]] & (g[branch]-{x})
                    if not t:break
                    assert len(t)==1
                    track.extend(t)
                if len(track)==7 and track[-1]==w:
                    vs=frozenset([x,a,b,c]+track)
                    assert len(vs)==10 and all(len(g[y]&vs)==3 for y in vs)
                    found.add(vs)
    return len(found)
def circle(q):
    return min(q[i:]+q[:i]for i in range(len(q)))
def analyze(rows,shift,n):
    g=defaultdict(set)
    for a in rows:
        link(g,'root',a)
        for i in range(n):link(g,a,(a,i))
    for (a,b),k in shift.items():
        assert shift[b,a]==(-k)%n
        if a<b:
            for i in range(n):link(g,(a,i),(b,(i+k)%n))
    girth(g)
    assert petersen(g)==0
    arcs=Counter()
    F=0
    for a,b,c in permutations(rows,3):
        if (a,b) not in shift or (b,c) not in shift or (c,a) not in shift:continue
        step=(shift[a,b]+shift[b,c]+shift[c,a])%n
        seen=set()
        for i in range(n):
            if i in seen:continue
            cycle=[]
            j=i
            while j not in cycle:
                cycle.append(j)
                j=(j+step)%n
            seen.update(cycle)
            if len(cycle)!=6:continue
            F+=1
            w=circle(cycle)
            send=[(u+shift[a,b])%n for u in w]
            t=circle(send)
            d=t.index(send[0])
            arcs[a,tuple(w),b,tuple(t),d]+=1
    assert F%6==0
    F//=6
    assert all(v==1 for v in arcs.values())
    boundary=Counter()
    for (a,w,b,t,d) in arcs:
        if (b,t,a,w,(-d)%6) not in arcs:boundary[a,w,b,t,d]=1
    assert (sum(e[-1]for e in arcs)-2*F)%6==0
    assert (sum(e[-1]for e in boundary)-2*F)%6==0
    assert Counter((a,w)for a,w,b,t,d in boundary)==Counter((b,t)for a,w,b,t,d in boundary)
    free=len(boundary)//2
    print("chart",len(g),"vertices",F,"six-faces",free,"unpaired sides","residue",2*F%6)
    return F,free
def put(S,a,b,k,n):
    S[a,b]=k%n
    S[b,a]=(-k)%n
# A triangulated torus with 36 parent vertices, six labels per parent.
rows=list(product(range(6),repeat=2))
s={}
for i,j in rows:
    u=(i,j)
    put(s,u,((i+1)%6,j),0,6)
    put(s,u,(i,(j+1)%6),2*i,6)
    put(s,u,((i+1)%6,(j+1)%6),2*i+1,6)
assert analyze(rows,s,6)==(72,0)
del s[(0,0),(1,1)],s[(1,1),(0,0)]
assert analyze(rows,s,6)==(70,4)
# Two disjoint six-cycles on the same parent triangle.
s={}
put(s,0,1,0,12)
put(s,1,2,0,12)
put(s,2,0,2,12)
assert analyze([0,1,2],s,12)==(2,6)
# Test invariance of the six agreement bits under every nonzero shift.
# A nonzero rotation cannot leave a nonempty set of at most two
# consecutive missed slots invariant.
for shift in range(1,6):
    for bits in product(range(2),repeat=6):
        if any(bits[i]!=bits[(i+shift)%6]for i in range(6)):continue
        if any(all(bits[(i+j)%6]for j in range(4)) for i in range(6)):assert all(bits)
print("all invariant masks passed")

# Positive control. Around any Petersen vertex the three neighbours
# have six other neighbours in cyclic order ABCABC, so the walk
# detector finds any embedded copy. Short cycles forbid extra edges.
control=defaultdict(set)
for i in range(5):
    link(control,i,(i+1)%5)
    link(control,i,i+5)
    link(control,i+5,5+(i+2)%5)
girth(control)
assert petersen(control)==1
print("Petersen control 1, three partial graphs 0 each")

# The actual 57 by 56 rooted tree with only certain sibling-group
# pairs matched. Use eight six-label and two four-label blocks.
def large():
    g=defaultdict(set)
    for i in range(57):
        link(g,-1,i)
        for j in range(56):link(g,i,(i,j))
    for i,j in product(range(6),range(9)):
        a=i*9+j
        for p,q,d in [(1,0,0),(0,1,2*i),(1,1,2*i+1)]:
            b=((i+p)%6)*9+(j+q)%9
            for z in range(56):
                off,k=(0,6) if z<48 else (48,4)
                zz=off+((z-off)//k)*k+(z-off+d)%k
                link(g,(a,z),(b,zz))
    return g

G=large()
assert len(G)==3250 and Counter(map(len,G.values()))=={7:3024,1:168,57:58}
girth(G)
assert petersen(G)==0
print("3250 vertices, degrees 57:58 7:3024 1:168, no triangles, quadrangles or Petersen")
# Recover the matching maps from graph edges. Count every supported
# triple once at each of its three sides and check the reverse laps.
m=defaultdict(dict)
for a,i in (v for v in G if type(v)==tuple):
    for v in G[a,i]:
        if type(v)==tuple:
            b,j=v
            assert i not in m[a,b]
            m[a,b][i]=j
assert len(m)==324 and all(set(v.values())==set(range(56))for v in m.values())
six=Counter()
hist=Counter()
for a,b in combinations(range(57),2):
    if (a,b) not in m:continue
    for c in range(57):
        if (a,c) not in m or (c,b) not in m:continue
        lap=[m[b,a][m[c,b][m[a,c][i]]] for i in range(56)]
        unseen=set(range(56))
        types=Counter()
        while unseen:
            i=min(unseen)
            path=[]
            while i in unseen:
                unseen.remove(i)
                path.append(i)
                i=lap[i]
            assert i==path[0]
            types[len(path)]+=1
            if len(path)==6:six[a,b,tuple(circle(path))]+=1
        assert types=={6:8,4:2}
        hist[a,b]+=1
assert len(hist)==162 and set(hist.values())=={2}
assert all(v==1 and six[a,b,tuple(circle(w[::-1]))]==1 for (a,b,w),v in six.items())
assert len(six)==2592
print("root matched pairs",len(m)//2,"triples",sum(hist.values())//3,
      "six-faces",len(six)//3,"full pairs",len(six)//2,"free 0")
