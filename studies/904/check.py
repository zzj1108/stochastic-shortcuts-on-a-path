"""Audit all Lean reports and independently check the numerical boundaries."""
from pathlib import Path
import re
from itertools import product
if not __debug__:raise RuntimeError("Enable assertions")
for filename,report in [("P904.lean","build.log")]:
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

def sign(p):
    return sum(a>b for i,a in enumerate(p) for b in p[i+1:])%2

def test_table(rows):
    n=len(rows)+1
    own={(a,b):c for c,r in enumerate(rows) for a,b in enumerate(r)}
    assert len(own)==n*(n-1)
    t=[[own[row[i],i]for row in rows] for i in range(n)]
    for p in t:
        assert sorted(p)==list(range(n-1))
    assert (sum(map(sign,t))+sum(map(sign,rows)))%2==comb(n,2)%2
    assert sum(sum(i==j for i,j in enumerate(p)) for p in t)==2*sum(
        len(c)==2 for r in rows for c in cycles(r))
for n in (4,5,6):
    cnt=0
    for rs in tables(n):
        test_table(rs);cnt+=1
    assert cnt=={4:4,5:56,6:9408}[n]
    print('Arc sign and fixed points, order and table count',n,cnt)
test_table([[(i+j)%56 for i in range(56)] for j in range(1,56)])
for a in range(2,28):
    # Prescribed row with two cycles of lengths a and 56-a.
    rows=complete(56,[[list(range(a))+[0],list(range(a,56))+[a]]])
    test_table(rows)
print('Order 56 sign checks, cyclic table and seeded completions',1,26)

# Five successive star matches. Re-root by cyclic rotation and reverse
# a lap by inversion. Exhaust all choices on three labels.
G=list(permutations(range(3)))
for a in product(G,repeat=5):
    types=set()
    for i in range(5):
        p=tuple(range(3))
        for g in a[i:]+a[:i]:p=tuple(g[j]for j in p)
        assert sign(p)==sum(map(sign,a))%2
        inv=tuple(p.index(j)for j in range(3))
        for v in p,inv:types.add(tuple(sorted(map(len,cycles(v)))))
    assert len(types)==1
print('All rooted readings of five matches on three labels',len(G)**5)

# Gauge-fix the six edges from vertex 0; the remaining 15 are free.
edges=list(combinations(range(1,7),2))
triples=list(combinations(range(7),3))
for mask in range(1<<len(edges)):
    S={e for i,e in enumerate(edges) if mask>>i&1}
    negative=[x for x in triples if sum(e in S for e in combinations(x,2))%2]
    cnt=Counter(e for x in negative for e in combinations(x,2))
    marked={e for e,t in cnt.items() if t%2}
    assert all(sum(i in e for e in marked)%2==0 for i in range(7))
    assert negative==[x for x in triples if sum(e in marked for e in combinations(x,2))%2]
    degrees=[sum(i in e for e in marked) for i in range(7)]
    js=[sum(e in marked for e in combinations(x,2))for x in triples]
    wedges=sum(d*(d-1) for d in degrees)
    assert 2*len(marked)==sum(degrees)<=wedges==sum(j*(j-1) for j in js)
    assert sum(js)==5*len(marked) and 3*len(negative)+wedges<=3*sum(js)
    assert 3*len(negative)<=(3*(7-2)-2)*len(marked)
print('Root sign assignments up to switching, order 7',1<<len(edges))

def parts(n,m=1):
    if n==0:yield ();return
    for a in range(m,n+1):
        for p in parts(n-a,a):yield (a,)+p
cnt=0
for p in parts(55):
    count=sum(a for a in p if a>2)
    odd=(55-len(p))%2
    assert 3+2*odd<=count+5*p.count(1)
    if not p.count(1) and count==3:assert not odd and p.count(2)==26
    cnt+=1
print('Pentagon cycle types',cnt)

# Test adjacency across the three sides directly on words.
def word(w):
    k=len(w)//3
    h=max(Counter(w).values())
    q=[sum(w[i]!=w[i-3] for i in range(j,len(w),3)) for j in range(3)]
    m=sum(x==w[i-1] for i,x in enumerate(w))
    l=sum(q)
    if 0 in q:
        assert 9*k+m<=9*h+15*l
        if k<=7 and l:assert 9*k+9+m<=9*h+15*l
    else:
        assert 2*m+3*k<=l*h
        if m:
            assert 3*k+h<=l*h
            if l*h<3*k+2*h:
                assert 2*m<=h
                if l<=10:assert m+k<=3*h
                if l==9:assert 2*k<=5*h

for k,alphabet in [(3,4),(4,3),(5,2)]:
    for v in product(range(alphabet),repeat=3*k-1):word((0,)+v)
    print('Colour words, period, alphabet and count',k,alphabet,alphabet**(3*k-1))

# Relax cyclic words to the parameters h, changes, and maximum possible
# adjacent agreements. For constant sides the analytic lower bound
# is attained by using three different colours. For nonconstant sides
# test all change counts up to 3k.
profiles={}
tested=0
for k in range(3,57):
    best={(k,0):9*k+9*(k==3)}
    for l in range(6,3*k+1):
        for h in range((k-1)//(l//3)+1,3*k+1):
            spare=l*h-3*k
            m=min(3*k,spare//2)
            if spare<h:m=0
            elif spare<2*h:
                m=min(m,h//2)
                if l<=10:m=min(m,3*h-k)
                if l==9 and 2*k>5*h:m=0
            assert m>=0
            c=9*h+15*l+9*(k==3)-m
            best[h,l]=c
            tested+=1
    profiles[k]=best
lowest={k:min(v.values())for k,v in profiles.items()}
print('Nonconstant lap profiles',tested)
n=0;cheap=set();almost=set()
for p in parts(56,2):
    f=p.count(2)
    s=int(p==(56,))
    v=sum(lowest[k] for k in p if k!=2)+36*f+27*s
    assert v>=333
    if f==s==0 and v<351:
        assert len(p)==2 and max(p)>=50
        almost.add(p)
        a,b=p
        if v<342:
            for (h,l),c in profiles[b].items():
                if c+lowest[a]<342:cheap.add((a,b,h,l))
    n+=1
assert cheap=={(3,53,18,9),(4,52,18,9),(4,52,13,12),(5,51,17,9)}
print('Period partitions including transpositions',n)
print('Below 351 without a transposition or a single lap',sorted(almost))
print('Below 342, small and large periods, large h and changes',sorted(cheap))
possible=[]
for d in range(5):
    for extra in range(4):
        for a in product((16,17,18),repeat=extra):
            k=13*d+sum(a)
            if d%2==0 and k in (50,51,52,53,56):
                assert (d,extra)in [(0,3),(4,0)]
                possible.append((k,d,extra))
print('Inherited profiles',sorted(set(possible)))
m=[b for b in range(56) if (165+b)%2==0 and 168<=16*b]
assert min(m)==11
print('Minimum isolated population and turn count',min(m),165+min(m))
N=3250*comb(57,3)
T=3250*comb(57,2)
L=168*T
R=1332*N+528*T
assert R==129405276000 and R//9==14378364000
assert (R+3912*L)//3==1179461556000
assert (R-63*L)//36==2069613000
print('N, tables, minimal L, threshold, minimal-case bound',N,T,L,R,(R-63*L)//36)
