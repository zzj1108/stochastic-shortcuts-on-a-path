"""Independent integration at both rational witnesses. Python 3.10+, no packages."""
from pathlib import Path
from fractions import Fraction as Q
from decimal import Decimal as D, localcontext
from itertools import product, permutations
import re
from integration import cost

if not __debug__:
    raise RuntimeError("Run without -O")
source=(Path(__file__).resolve().parents[1]/"Numbers32.lean").read_text()
P=Q("0.163550351076339787979308972494")
def dec(x):
    with localcontext() as ctx:
        ctx.prec=17
        return f"{D(x.numerator)/D(x.denominator):.14E}"

def layout(s):
    a,b,c,d=(Q(re.search(r"def "+s+j+r" : ℝ := (\d+) / 10\^42",source)[1])/10**42 for j in 'abcd')
    assert 0<a<b<c<d<1
    return ((a,b),(a,c),(a,d)) if s=="H" else ((a,c),(a,d),(b,d))

def states(s):
    E=layout(s)
    vals={k:cost(tuple(e for e,b in zip(E,k) if b)) for k in product([0,1],repeat=3)}
    a=source.split("def "+s+"tab : Table :=")[1].split("⟩")[0]
    raw=[Q(int(x),int(y)) for x,y in re.findall(r"(\d+) / (\d+)",a)]
    assert vals[(0,0,0)]==Q(1,3)
    assert raw==[vals[tuple(map(int,b))] for b in "100 010 001 110 101 011 111".split()]
    print(s, "all 8 state costs checked by polygon integration")
    return vals

def expectation(values,p):
    from math import prod
    return sum(Ds*prod(q if b else 1-q for q,b in zip(p,S)) for S,Ds in values.items())

def grad(v):
    def E(i,b):
        return expectation(v,[b if j==i else P for j in range(3)])
    return [E(i,1)-E(i,0) for i in range(3)]

H,W=map(states,"HW")
d=expectation(H,[P]*3)-expectation(W,[P]*3)
assert Q(4,10**34)<=d<=Q(5,10**34)
print("Base gap H-W",dec(d))
g,h=grad(H),grad(W)
print("H derivatives",*(dec(x) for x in g))
print("W derivatives",*(dec(x) for x in h))
assert sum(g)-sum(h)>=Q(646,10**6)
vertices=[(-1,0,-1),(-1,0,0),(0,1,0),(0,1,1)]
m=min(sum((x-y)*v for x,y,v in zip(p,h,z)) for p in permutations(g) for z in vertices)
print("Minimum frozen slope gap over 6 permutations and 4 vertices",dec(m))
assert m>=Q(37,10**6)
assert Q(37-16,10**6)-Q(36,10**36)-Q(202512,10**10)>0
for q in [Q(1,10**30),Q(1,10**12),Q(1,3*10**10)]:
    eq=[P-q]*3
    alt=[P-3*q,P,P]
    assert sum(eq)==sum(alt)
    a=expectation(W,eq)-expectation(H,eq)
    b=min(expectation(H,p) for p in permutations(alt))-expectation(W,alt)
    assert a>=q/10000 and b>=Q(1,10**34)+Q(16,10**6)*3*q
    print("h",dec(q),"uniform W-H",dec(a),"split best frozen H-W",dec(b))
print("Frozen-site audit passed. Reoptimizing the hub is handled in Lean.")
