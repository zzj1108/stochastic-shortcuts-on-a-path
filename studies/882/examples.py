"""Small independent checks of incidences, charges and cyclic spacing."""
from itertools import product,combinations
from collections import Counter,defaultdict
if not __debug__:raise RuntimeError("Enable assertions")

def p(i,j):return 'p'+str(i%4)+str(j%4)
def r(i):return 'r'+str(i)
def c(i):return 'c'+str(i)
def swap(t):
    if t in ('x','y'):return 'y' if t=='x' else 'x'
    if t.startswith('p'):return t[0]+t[2]+t[1]
    return ('r' if t[0]=='c' else 'c')+t[1]
def chart(h,v):
    E=defaultdict(set)
    def add(a,b):
        assert a!=b
        E[a].add(b)
        E[b].add(a)
    add('x','y')
    for i in range(4):
        add('x',r(i));add('y',c(i))
        for j in range(4):add(r(i),p(i,j));add(c(j),p(i,j))
        add(p(0,i),p(1,i+1));add(p(i,0),p(i+1,1))
    if h:add('p02','p31')
    if v:add('p20','p13')
    return E

H='x p01 y r0 c1'.split()
path='p31 r3 p30 c0 p00 p11 r1 p12 c2 p02'.split()
for a,b in product(range(2),repeat=2):
    E=chart(a,b)
    bad=[(x,y)for x,y in combinations(E,2)if len(E[x]&E[y])>1]
    assert not any(E[x]&E[y] for x in E for y in E[x])
    assert bool(bad)==bool(a*b)
    for flip,close in [(False,a),(True,b)]:
        star,seq=(list(map(swap,H)),list(map(swap,path))) if flip else (H,path)
        assert len(set(seq+star))==15
        for i,t in enumerate(seq):
            assert set(star)&E[t]=={star[(i-6)%5]}
            if i:assert t in E[seq[i-1]]
        assert (seq[0] in E[seq[-1]])==bool(close)
    print("proposed closures",a,b,"pairs with multiple meetings",len(bad))

# 5 denotes any period at least five. A deleted start is sent either
# to itself (poor), or to its first intervening state (distance 2,3).
def receivers(q):
    poor=g2=g3=0
    m=q.count(3)
    w=q.count(4)
    a=sum(q[i-1]==q[i]==3 for i in range(6))
    b=sum(q[i-1]==q[i]==4 for i in range(6))
    alt=int(all((q[i]==4)!=(q[i-1]==4) for i in range(6)))
    if m<=1 and alt:poor=1
    for i in range(6):
        z=q[i:]+q[:i]
        g2+=int(z==(5,4,4,3,4,4))
        g3+=int(z[:5]==(5,4,3,3,4) or z[:0:-1][:4]==(4,3,3,4) and z[0]==5)
    assert w<=2+b+alt and m<=2+a
    assert (poor>0)+(g2>0)+(g3>0)<=1
    assert m+poor+g2+g3<=2+2*a
    if alt:assert q.count(5)>=1
    return poor,g2,g3
dist=Counter(receivers(q) for q in product((3,4,5),repeat=6)
    if max(q[::2].count(3),q[1::2].count(3))<3)
print('state words',sum(dist.values()),'maximal candidate loads',sorted(dist.items()))
assert max(map(sum,dist))==2

# List all possible first intervening words, filling every unknown
# branch and internal child independently.
for gap in (1,2,3):
    fixed={};ok=True
    for i in (0,gap):
        for j,val in enumerate((4,3,4,3,4)):
            pos=('t',i+j//4) if j in (0,4) else ('s',i+j)
            if fixed.setdefault(pos,val)!=val:ok=False
    assert ok==(gap!=1)
    if not ok:continue
    slots=[('t',1),('s',4),('s',3),('s',2),('t',2)]
    middle=[(5,)+w for w in product(*[(fixed[k],) if k in fixed else (3,4,5)for k in slots])]
    assert all(receivers(x)[gap-1]>=1 for x in middle)
    print('gap',gap,'intervening words',middle)

# A flip at tip j preserves all centres except j and j+3.
moves=[{j for j in range(3)if i%3!=j} for i in range(6)]
assert all(moves[i]==moves[i+3] and len(moves[i])==2 for i in range(3))

count=Counter()
for z in product(range(2),repeat=15):
    if any(z[i]*z[i-1] for i in range(15)):continue
    g=sum(z[i]*z[i-2] for i in range(15))
    assert sum(z)<=7 and 3*sum(z)<=15+g
    k=[int(z[i] and not any(z[(i+j)%15] for j in (1,2,3))) for i in range(15)]
    assert max(sum(k[i-j] for j in range(4)) for i in range(15))<=1
    assert sum(k)<=3
    count[sum(z),sum(k)]+=1
print('tested',2**15,'nonconsecutive',sum(count.values()),'max selected',max(x for x,y in count),
      'max retained',max(y for x,y in count))
