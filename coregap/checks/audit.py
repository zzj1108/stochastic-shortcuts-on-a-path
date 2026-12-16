"""Exact arithmetic cross-checks, independent of Lean. Run with Python 3.10+."""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from collections import Counter
from integration import cost, energy

if not __debug__:
    raise RuntimeError('Assertions must be enabled')
def C(L):return (-5*L**3+27*L**2-15*L+9)/48
def cross(L,i,j,s):
    return C(L)+2*(1-L-s)*i*i+(1+3*L+s)*j*j/4+s*(L*L+(6-5*s)*L+11*s*s-7*s+1)/16
def nest(L,i,j,s):
    return (C(L)+2*(1-L)*i*i+(1+3*L)*j*j/4+j*s*(5*L-1)/4+
            s*(16*L*(1-L)+(1-13*L)*s)/16)
def above_B(v):
    # B = (63 - 14 sqrt(14))/75
    return 63-75*v<=0 or (63-75*v)**2<=14**3
def words(prefix=''):
    if len(prefix)==6:
        yield prefix
        return
    for c in 'ABC':
        if c not in prefix and c!='ABC'[len(set(prefix))]:
            continue
        if prefix.count(c)<2:yield from words(prefix+c)
def match(word,points):
    return tuple(tuple(p for p,l in zip(points,word) if l==c) for c in 'ABC')
def sums(edges):
    return [sum(cost(u) for u in combinations(edges,k)) for k in range(1,4)]
def W(p):
    r=p/(1-p)
    return (Q(67014,10**5)-(59914+6716*r+5507*r*r)/10**5-Q(1,20000))/Q(2427,10000)

short=Counter()
count=0
for a,b,c,d in combinations_with_replacement([Q(i,6) for i in range(7)],4):
    L,i=a+1-d,(a+d-1)/2
    x,y,z=b-a,c-b,d-c
    sep=cost(((a,b),(c,d)))
    assert sep==cost(((a,b),))+cost(((c,d),))-Q(1,3)
    X=cost(((a,c),(b,d)))
    N=cost(((a,d),(b,c)))
    assert all(above_B(v) for v in (sep,X,N))
    gaps=[x,y,z]
    s=min(gaps)
    short[gaps.index(s)]+=1
    gaps.remove(s)
    assert X==cross(L,i,(gaps[0]-gaps[1])/2,s)
    assert N==nest(L,i,(y-max(x,z))/2,min(x,z))
    count+=1
print('Ordered endpoint tuples',count,'pair cases',3*count)
print('Crossing minimum gap, first in ties',*[short[i] for i in range(3)])
B0=Q(303337045290423,10**15)
assert cost(((B0/2,Q(1,2)),(Q(1,2),1-B0/2)))==C(B0)
print('Three-site rational test near the optimum',float(C(B0)))
w=list(words())
assert len(w)==15
possible=[u for u in w if len(set(u[:3]))==3]
assert len(possible)==6
print('Surviving orders after the overlap test',*possible)
a,b,c,d=[Q(i,10**6) for i in (174771,281289,681191,832689)]
trial=((a,c),(a,d),(b,d))
S,T,U=sums(trial)
assert S<=Q(59914,100000) and T<=Q(49181,100000) and U<=Q(13181,100000)
print('Reference S T U',S,T,U)
assert energy(trial,Q(1,4))==Q(11999607870396515401,48000000000000000000)
print('Reference energy at one quarter',energy(trial,Q(1,4)))
assert W(Q(2,5))==Q(1531,218430)>Q(7,1000)
print('Uniform width at p=2/5',W(Q(2,5)))
trials=0
for points in ([Q(i,10) for i in [0,2,3,6,8,10]],[a,a,b,c,d,d],[Q(i,10) for i in [1,2,4,4,6,9]]):
    for word in w:
        edges=match(word,points)
        width=min(y for x,y in edges)-max(x for x,y in edges)
        L,M,H=sums(edges)
        assert H>=Q(7674,100000) and M>=3*Q(14155,100000)
        assert L>=Q(67014,100000)-Q(2427,10000)*max(0,width)
        if width<=Q(19,100):assert L>=Q(6281,10000)
        for p in [Q(1,10),Q(1,4),Q(2,5)]:
            if energy(edges,p)<=energy(trial,p)+p*(1-p)**2/20000:
                assert width>=W(p)
                if p<=Q(1,4):assert width>Q(19,100)
            trials+=1
print('Three-chord checks, including ties',trials)
for n in [600,1400,55000,335000]:
    ceiling=Q(59914,10**5)+Q(6716,3*10**5)+Q(5507,9*10**5)+Q(224,9*n)
    if n==600:assert ceiling<Q(67014,10**5)-Q(2427,10**4)*Q(4,1000)
    if n==1400:assert ceiling<Q(67014,10**5)-Q(2427,10**4)/10
    if n==55000:assert ceiling<Q(6281,10**4)
    if n==335000:assert ceiling<Q(62772,10**5)
    print('Finite transfer at',n,'upper bound for S',ceiling)
print('All checks passed.')
