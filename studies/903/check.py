"""Audit all Lean reports and independently check the numerical boundaries."""
from pathlib import Path
import re
from itertools import product
if not __debug__:raise RuntimeError("Enable assertions")
for filename,report in [("P903.lean","build.log")]:
    src=Path(filename).read_text()
    assert not re.search(r'\b(unsafe|partial_fixpoint|admit|axiom|sorry|native_decide)\b',src)
    names=re.findall(r'^#print axioms (.+)$',src,re.M)
    log=Path(report).read_text().splitlines()
    decl=re.findall(r'^(?:@\[simp\] )?theorem ([\w.]+)',src,re.M)
    assert len(names)==len(set(names))==len(log)==len(decl)
    for a,n,s in zip(decl,names,log):
        assert n.endswith('.'+a) and s.startswith("'"+n+"' ")
        if s.endswith('does not depend on any axioms'):continue
        deps=s.split('depends on axioms: [')[1].removesuffix(']').split(', ')
        assert set(deps)<={'Classical.choice','propext','Quot.sound'}
    print("Lean theorem reports",len(log))
from itertools import combinations
from collections import Counter
from itertools import permutations
from math import comb

def cycles(p):
    seen=set()
    for i in range(len(p)):
        if i in seen:continue
        a=[]
        j=i
        while j not in seen:
            seen.add(j);a.append(j);j=p[j]
        assert j==i
        yield tuple(a)

def tables(n):
    """One representative per row reordering. The owner of 0 -> j is j-1."""
    pool=[[]for _ in range(n)]
    for row in permutations(range(n)):
        if all(a!=b for a,b in enumerate(row)):
            pool[row[0]].append((row,sum(1<<(n*i+j)for i,j in enumerate(row))))
    def rec(p,mask):
        if len(p)==n-1:
            yield p
        else:
            for row,m in pool[len(p)+1]:
                if m&mask==0:yield from rec(p+[row],mask|m)
    return rec([],0)

def audit(rows,counts):
    n=len(rows)+1
    own={(a,b):c for c,row in enumerate(rows)for a,b in enumerate(row)}
    assert len(own)==n*(n-1)
    turns=[[own[rows[c][a],a]for c in range(n-1)]for a in range(n)]
    typ={}
    for i,t in enumerate(turns):
        assert sorted(t)==list(range(n-1))
        for z in cycles(t):
            for c in z:typ[c,i]=len(z)
    desc={}
    for c,row in enumerate(rows):
        for lap in cycles(row):
            k=len(lap)
            color=[turns[i][c]for i in lap]
            corners=[i for i in range(k)if color[i-1]!=color[i]]
            tri=all(typ[c,lap[i]]==3 for i in corners)
            for i,v in enumerate(lap):
                assert (k==2)==(typ[c,v]==1)
                assert (i in corners)==(typ[c,v]>=3)
                desc[c,v]=(k,len(corners),tri)
    for i,t in enumerate(turns):
        for face in cycles(t):
            if len(face)!=3:continue
            for j,c in enumerate(face):
                d,f=face[j-2],face[j-1]
                k,q,ok=desc[c,i]
                if k!=n:continue
                if q==3 and ok:
                    counts['clean']+=1
                    assert min(desc[d,i][1],desc[f,i][1])>=4
                if q==2:
                    counts['two']+=1
                    for name in d,f:
                        l,z,_=desc[name,i]
                        assert z==2 and l<n
                if q>=3 and min(desc[d,i][1],desc[f,i][1])>=3:
                    path=[]
                    for name in face:
                        dest=t[name];a=i
                        while turns[a][name]==dest:
                            a=rows[name][a]
                            path.append(a)
                    assert len(set(path+[i]))==1+len(path)<=n
                    counts['arms']+=1
    counts['tables']+=1

for n in [4,5,6]:
    cnt=Counter()
    for rs in tables(n):audit(rs,cnt)
    print('Order',n,sorted(cnt.items()))
    assert cnt['tables']=={4:4,5:56,6:9408}[n]

# Explicit partial Latin rectangles, completed by augmenting paths.
# The forced cases need not occur in the smaller exhaustive sample.
def complete(n,paths):
    rows=[[-1]*n for _ in range(n-1)]
    used={(x,x)for x in range(n)}
    for row,runs in zip(rows,paths):
        for run in runs:
            for i,j in zip(run,run[1:]):
                assert row[i]==-1 and j not in row and (i,j)not in used
                row[i]=j;used.add((i,j))
    for row in rows:
        match={}
        avail=[j for j in range(n)if j not in row]
        def insert(i,seen):
            for j in avail:
                if j in seen or (i,j) in used:continue
                seen.add(j)
                if j not in match or insert(match[j],seen):
                    match[j]=i
                    return True
            return False
        for i,b in enumerate(row):
            if b<0:assert insert(i,set())
        for j,i in match.items():
            row[i]=j;used.add((i,j))
    assert len(used)==n*n
    return rows

digon=complete(10,[[list(range(10))+[0]],[[5,4,3,2,1,0,5]],[[0,9,8,7,6,5,0]]])
fan=complete(15,[[list(range(15))+[0]],
    [[12,5,4,3,2,1,0,7]],[[2,10,9,8,7,6,5,12]],[[7,0,14,13,12,11,10,2]]])
D56=complete(56,[[list(range(56))+[0]], [list(range(28,-1,-1))+[28]],
                  [[0]+list(range(55,27,-1))+[0]]])
F56=complete(56,[[list(range(56))+[0]],[[47]+list(range(19,-1,-1))+[28]],
    [[9]+list(range(38,18,-1))+[47]],[[28,0]+list(range(55,37,-1))+[9]]])
for rs,key in [(digon,'two'),(fan,'clean'),(D56,'two'),(F56,'clean')]:
    cnt=Counter()
    audit(rs,cnt)
    assert cnt[key]>0
    print('Seeded example, order',len(rs)+1,sorted(cnt.items()))

def parts(n,m=1):
    if n==0:yield ();return
    for a in range(m,n+1):
        for p in parts(n-a,a):yield (a,)+p

count=0
for p in parts(55):
    f=p.count(1)
    q=sum(k for k in p if k>=3)
    b=sum(k for k in p if k>=4)
    assert 2*b+15<=5*q+15*f
    count+=1
print('Cycle types on 55 names',count)

def w3(x,y,z):
    if max(x,y,z)<=19:return 2
    if max(x,y,z)==20:
        if x==y==18:return -4
        return 0 if x+y==38 else -1
    if sorted((x,y,z))==[14,21,21]:return 0
    return -4
# For each junction arm pair find the largest weight obtainable
# on a 56-cycle with three runs, optimizing over the third length.
def arm(a,b):
    z=56-a-b
    return w3(a,b,z) if z>0 else -4
for x,y,z in product(range(1,56),repeat=3):
    if x+y+z<=55:
        assert arm(x,y)+arm(y,z)+arm(z,x)<=0
print('Ordered positive arm triples within 55 labels',comb(55,3))

# On one full row try all run lengths. For q>=7, even ignoring h,
# the worst weights -4q and -q suffice for both inequalities
# except for the small-margin classification at q=7, where h>=1.
assert 57*7+11>405 and 24*7>138
tight=set()
def row(h,q,f,w,v,has,whole):
    assert 11*h+61*q+29*f+w>=398 and 3*h+25*q+9*f+v>=138
    if 11*h+61*q+36*f+w<=405:
        assert (q==3 and not has) or (q==4 and f==0 and h==14 and whole)
        tight.add((q,h,f))

def lens(n,q,m=1):
    if q==1:
        if n>=m:yield (n,)
        return
    for a in range(m,n//q+1):
        for p in lens(n-a,q-1,a):yield (a,)+p

row(56,0,0,0,0,False,True)
full=0
for q in range(2,7):
    for p in lens(56,q):
        h=max(p)
        w=-4*q
        if q==3:w=sum(w3(*u)for u in [p,p[1:]+p[:1],p[2:]+p[:2]])
        if q==4 and h<=17:w=0
        v=2*q if q in (2,3) else -q
        row(h,q,0,w,v,14 in p,True)
        full+=1
print('Full row profiles at two through six changes',full)

# For all non-full rows, minimize h separately for each q, track count
# (truncated at two) and presence of a length-14 run. Counts of closed
# cycles are restored at the end. The q=0 constant cycle counts as no run.
opts={}
for k in range(3,56):
    opts[k]={(0,False):k}
    for q in range(2,min(6,k)+1):
        for p in lens(k,q):
            key=(q,14 in p)
            opts[k][key]=min(opts[k].get(key,1000),max(p))
dp=[{}for _ in range(57)]
dp[0][0,False,0]=0
for i in range(54):
    for k in range(3,min(56-i,55)+1):
        r=dp[i+k]
        for (a,b,c),h in dp[i].items():
            for (j,d),m in opts[k].items():
                if a+j<=6:
                    key=(a+j,b or d,min(2,c+1))
                    r[key]=min(r.get(key,999),h+m)
num=0
for f in range(29):
    for (q,has,c),h in dp[56-2*f].items():
        if f or c>=2:
            row(h,q,f,-4*q,0 if q==3 else -q,has,False)
            num+=1
print('Split or closed minimum profiles',num)
print('Surviving (q,h,f) at cost up to 405',sorted(tight))
# m=number of full four-run rows. Even total changes require m odd.
possible=[m for m in range(56) if (165+m)%2==0 and 2035+m<=2067]
assert all(m%2 and 4*m<3*56 for m in possible)
print('Candidate block sizes ruled out',possible)
tablesN=3250*comb(57,2)
cut=2068*tablesN//3
strong=10110*tablesN
floor=3250*57*56**2//10*15
assert cut==3575572000 and strong==52440570000
assert (strong-40*floor)==9*1953770000
print('Global thresholds',cut,strong)
print('Gains in score and at minimal L',cut-3527160000,(strong-40*floor)//9-1784328000)
