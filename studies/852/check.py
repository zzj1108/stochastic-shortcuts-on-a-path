"""Recheck the thresholds using radical inequalities and integer arithmetic.
Run without -O. No search libraries or external files are needed."""
import re
from itertools import combinations,product
from pathlib import Path
from math import isqrt
if not __debug__: raise ValueError('assertions disabled')
src=Path('P852.lean').read_text(encoding='utf8')
log=Path('build.log').read_text().splitlines()
decl=re.findall(r'^theorem (\w+)',src,re.M)
assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',src)
assert len(log)==len(decl)==36
for line,t in zip(log,decl):
    assert line.startswith("'S852."+t+"' ")
    if 'depends on axioms:' in line:
        assert set(line.split('[')[1].strip(']').split(', '))<={'propext','Classical.choice','Quot.sound'}
    else:assert 'does not depend on any axioms' in line
print('Lean declarations checked',len(decl))
n=3250
tests=evals=0
def check(t,z):
    global tests,evals
    k,num,L,A,B,D=z
    assert 2<=k<=56 and 1<=num<=604 and min(L,A,B,D)>0
    h=2*(604-num)
    assert 230*h*D>=15*A*(2*t-n) and 230*h*L>=30*A*(2*t-n)
    tests+=1
    for c in range(h//2+1):
        evals+=1
        x=h-2*c
        # Direct upper bound by the sum of the two radicals. Rounding
        # each radical up individually gives an integer strict check.
        radius=n*(D*D*x+L*L*c)-(D*x+L*c)**2
        r1=t*(n-t)*radius
        r2=c*(n-c)*x*(n-x)*D*D
        assert min(r1,r2)>=0
        demand=n*(D*(115-2*k)*x+L*(114-2*k)*c)
        mean=115*(t*(D*x+L*c)+D*c*x)
        assert mean+15*(isqrt(r1)+isqrt(r2)+2) < demand
        # Verify the tangent transfer to smaller supports as well.
        assert 230*(D*x+L*c)>=15*A*(2*t-n)
        assert 2*A*B*(demand-mean)>15*(B*(A*A*t*(n-t)+radius)+
            A*(B*B*c*(n-c)+D*D*x*(n-x)))
def unpack(s):
    return [tuple(map(int,w.split(',')))for w in re.findall('⟨([0-9,]+)⟩',s)]
for group,first,ks,factor,goal in [
        (1,1400,range(4,13),4,9629),
        (2,1400,range(2,15,2),1,2571),
        (3,580,range(12,40,3),4,6600)]:
    lines=src.split(f'def list{group} : List Block := [\n')[1].split('\n\n')[0].splitlines()
    u=first;res=[];initial=tests
    for line in lines:
        t=int(line.split('⟨')[1].split(',')[0])
        zs=unpack(line)
        assert zs and [z[0]for z in zs]==list(ks)[:len(zs)] and u<=t
        for z in zs:check(t,z)
        res.extend((factor*s+sum(z[1] for z in zs),s)for s in range(u,t+1))
        u=t+1
    assert u*factor>=goal and min(res)[0]>=goal
    print('group',group,'intervals',len(lines),'tests',tests-initial,'minimum and first witness',min(res))
for k,t,target in [(2,580,590),(12,1400,483)]:
    z,=unpack(src.split('def start'+str(k)+' : Test := ')[1].splitlines()[0])
    assert z[:2]==(k,target)
    check(t,z)
print('threshold tests',tests,'center counts checked',evals)
assert tests==278
assert all(13225*i*(2647-i)>225*(3250-i)*(603+i)for i in range(13,2635))
assert all(1231-2*(h+12)>=1206-2*h for h in range(604))
print('component splits and permutation losses verified')
# Verify the intersection premise concerning a second Petersen copy.
P=list(combinations(range(5),2))
adj=[set(i for i,w in enumerate(P)if not set(v)&set(w))for v in P]
cs={(i,j):next(iter(adj[i]&adj[j]))for i,j in combinations(range(10),2) if j not in adj[i]}
closed=[]
for mask in range(1,1023,2):
    S={i for i in range(10)if mask>>i&1}
    if all(i not in S or j not in S or k in S for (i,j),k in cs.items()):
        closed.append(len(S-adj[0]-{0}))
assert max(closed)==2
print('proper closed sets through a root',len(closed),'maximum far vertices',max(closed))
# Check both global bounds directly for all signed weights on the four
# triples of a tetrahedron. Include truncation, mixed signs and overlaps.
def pack(F,r):
    for i in range(len(F),-1,-1):
        for T in combinations(F,i):
            if all(sum(p<=f for f in T)<=r for p in pairs):return i
pairs=list(map(frozenset,combinations(range(4),2)))
faces=list(map(frozenset,combinations(range(4),3)))
cases=0
for w in product([-1,0,1,2,3,4,6],repeat=4):
    ef=[f for f,y in zip(faces,w)if y and y%2==0]
    of=[f for f,y in zip(faces,w)if y%2]
    ds={p:sum(y for f,y in zip(faces,w) if p<=f) for p in pairs}
    d=sum(y!=0 for y in ds.values());m=sum(y%2 for y in ds.values())
    first=4*len(ef)+2*pack(ef,1)+2*len(of)+pack(of,2)
    assert 2*d<=m+first
    o=0
    for i in range(4):
        vals=[y for p,y in ds.items()if i in p]
        odd=sum(y%2 for y in vals)
        assert odd%2==0
        o+=(sum(y!=0 for y in vals)+sum(y<0 and y%2 for y in vals)+
            sum(i in f for f in of)+odd//2)%2
    assert 2*d+o<=m+sum(min(abs(y),4) for y in ds.values())<=m+3*sum(min(abs(y),4)for y in w)
    cases+=1
print('signed abstract face assignments',cases)
# Conditional local prices for an independently generated grid.
for r,c in product(range(120),repeat=2):
    p=max(0,(r-c+2)//3,4 if r>0 and not c else 0)
    assert 2*int(r>0)+2*sum(r>k for k in range(2,15,2))<=r+r%2
    assert 12*int(r>0)+3*sum(r>k for k in range(12,40,3))<=3*p+12*int(c>0)+max(c-4,0)
print('local degree tests',120**2)
print('PASS. No degree-57 graph is assumed to have been constructed.')
