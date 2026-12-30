"""Reproduce Study 867 using standard Python, with assertions enabled."""
from itertools import product, combinations
from collections import Counter
from pathlib import Path
import re
if not __debug__:raise RuntimeError("Enable assertions")
src=Path("P867.lean").read_text()
log=Path("build.log").read_text().splitlines()
assert not re.search(r'\b(?:sorry|admit|axiom|native_decide|unsafe|partial)\b',src)
names=re.findall(r'^#print axioms (\S+)',src,re.M)
assert len(log)==len(names)==len(set(names))==src.count('theorem ')
for line,name in zip(log,names):
    assert line.startswith("'"+name+"' ")
    if not line.endswith('does not depend on any axioms'):
        ax=line.split("depends on axioms: [")[1].removesuffix("]").split(", ")
        assert set(ax)<={'Classical.choice','propext','Quot.sound'}
print('Lean axiom reports audited',len(log))
def build(q):
    N=[set()for _ in range(q*q+1)]
    def add(i,j):
        N[i].add(j);N[j].add(i)
    if q==3:
        pairs=list(combinations(range(5),2))
        for i,j in combinations(range(10),2):
            if not set(pairs[i])&set(pairs[j]):add(i,j)
    else:
        for i,j in product(range(5),repeat=2):
            add(5*i+j,5*i+(j+1)%5)
            add(25+5*i+j,25+5*i+(j+2)%5)
            for k in range(5):add(5*i+j,25+5*k+(i*k+j)%5)
    assert all(len(a)==q for a in N)
    assert all(len(N[i]&N[j])==int(j not in N[i])for i,j in combinations(range(len(N)),2))
    return N
from itertools import permutations
def turn(E,s):return {(c,s[a],b) for a,b,c in E}
def test(E,s):
    R=set(s);j={b:a for a,b in s.items()};N=len(s)
    assert all(s[a]!=a for a in R) and set(j)==R
    def reading(A):
        pr={(a,b) for a in R for b in R-{a,s[a]}}
        assert len(A)==len(pr)==N*(N-2)
        assert {(a,b)for a,b,c in A}=={(a,c)for a,b,c in A}=={(c,b)for a,b,c in A}==pr
        h={(b,c)for a,b,c in A if (a,c,b) in A}
        assert all((c,b) in h for b,c in h)
        return h
    F=turn(E,s);G=turn(F,s)
    assert turn(G,s)=={(s[a],s[b],s[c])for a,b,c in E}
    H=reading(E);W=reading(F);V=reading(G)
    assert W=={(s[a],b)for a,b,c in E if (j[b],s[a],c) in E}
    assert V=={(s[c],s[a])for a,b,c in E if (c,b,a) in E}
    # Reversing the ordered flag exchanges the first two coordinates.
    assert {(a,c)for a,b,c in E if (c,b,a) in E}=={(j[x],j[y])for x,y in V}
    return tuple(len(t)//2 for t in [H,V,W])

# In each row a the symbol at b encodes c for E(a,b,c).
# A dot marks an omitted ordered pair. No solver needed to verify.
abc="0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrst"
def decode(s,lines):
    assert len(lines)==len(s) and all(len(x)==len(s) for x in lines)
    return {(a,b,abc.index(x))for a,row in enumerate(lines)
            for b,x in enumerate(row) if x!='.'}
def read_cycles(lengths):
    s={}
    for n in lengths:
        m=len(s)
        for i in range(n):s[m+i]=m+(i+1)%n
    return s
def cycle(s,z):
    C=[z]
    while s[C[-1]]!=z:C.append(s[C[-1]])
    return C
def paths(s,E):
    # Follow the partner maps, stopping at the first missing record.
    j={b:a for a,b in s.items()}
    A={(b,c):a for a,b,c in E}
    B={(a,c):b for a,b,c in E}
    def image(r,x):
        a,b,c=x
        return dict(H=(a,c,b),V=(c,b,a),L=(j[b],s[a],c))[r]
    h={z:A[z,s[z]]for z in s if s[s[z]]!=z}
    d=Counter(b for a,b,c in E if (a,c,b) in E)
    v={z:B[z,j[z]]for z in h}
    counts={}
    for z,k in h.items():
        x=k,z,s[z]
        records=set()
        steps=0
        for r in 'LHVLHV':
            y=image(r,x)
            assert image(r,y)==x and y!=x
            if y not in E:break
            steps+=1
            records.add((r,tuple(sorted((x,y)))))
            x=y
        assert steps==len(records)
        counts[z]=steps
        if counts[z]>=4:
            assert v[z]==s[s[k]] and (v[z]==k)==(len(cycle(s,k))==2)
        if counts[z]==6:
            assert h[j[z]]==s[s[k]]
            if d[z]>=53:
                assert s[s[k]]==k
    seen=set();arcs=[]
    for z,k in sorted(h.items()):
        C=cycle(s,z)
        if z in seen or len(C)!=4 or not all(counts[a]==6 for a in C):continue
        seen.update(C)
        D=cycle(s,k)
        assert set(C).isdisjoint(D) and len(D) in (2,4,8)
        assert all(h[a] in D for a in C)
        arcs.append((z,min(D),len(D)))
        if len(D)==4:
            for a,y in product(C,D):
                assert (y,j[y],a) not in E
                assert (j[y],a,s[y]) not in E
                if h[y]==a:assert counts[y]==0
    return h,v,d,counts,arcs
def allocation(s,E):
    j={b:a for a,b in s.items()}
    h,v,d,counts,arcs=paths(s,E)
    charge={};used=Counter()
    for z,k in h.items():
        if counts[z]!=6 or len(cycle(s,z))!=4:continue
        for a,b,c in [(j[z],s[k],s[z]),(z,v[z],j[z])]:
            assert (a,b,c) in E and (a,c,b) in E
            label=tuple(sorted((b,c)))
            assert label not in charge
            charge[label]=z
    for z,y,n in arcs:
        C=set(cycle(s,z));D=set(cycle(s,y))
        pairs=[t for t,a in charge.items()if a in C]
        assert len(pairs)==8 and C.isdisjoint(D)
        deg=Counter(a for t in pairs for a in t)
        assert set(deg)==C|D
        assert all(deg[a]==2 for a in C)
        assert all(deg[b]==8//n for b in D)
        used.update(deg)
    assert sum(t%2 for t in used.values())<=8*sum(n==8 for z,y,n in arcs)
    return len(charge)
def report(name,s,E):
    totals=test(E,s)
    j={b:a for a,b in s.items()}
    H=Counter(b for a,b,c in E if (a,c,b) in E)
    V=Counter(a for a,b,c in E if (c,b,a) in E)
    L=Counter(b for a,b,c in E if (j[b],s[a],c) in E)
    best=max(min(H[z],V[z],H[s[z]],V[s[z]],L[j[z]]) for z in s)
    print("best prior minimum",best)
    assert best<53 and sum(totals)<4425
    print("distinct H records charged",allocation(s,E))
    assert len(s)==56 and len(E)==3024
    h,v,d,counts,arcs=paths(s,E)
    for _ in range(2):
        E=turn(E,s)
        allocation(s,E)
    swaps=sum(s[s[z]]==z for z in s)//2
    print(name,'H V L',totals,'swaps',swaps,'h0 b0 deg0 steps0',h[0],v[0],d[0],counts[0])
    print('  paths >=4, full, aligned >=4',sum(w>=4 for w in counts.values()),
          sum(w==6 for w in counts.values()),sum(w>=4 and h[z]==v[z] for z,w in counts.items()))
    print('  transfers (start, target minimum, period)',arcs)
    return h,v,d,counts,arcs
core8=[(0, 2, 6), (0, 3, 4), (0, 4, 3), (0, 5, 7), (0, 6, 2), (0, 7, 5), (1, 0, 7), (1, 3, 5), (1, 4, 6), (1, 5, 3), (1, 6, 4), (1, 7, 0), (2, 0, 4), (2, 1, 7), (2, 4, 5), (2, 5, 6), (2, 6, 0), (2, 7, 1), (3, 1, 6), (3, 2, 5), (3, 4, 1), (3, 5, 2), (3, 6, 7), (3, 7, 4), (4, 0, 6), (4, 1, 2), (4, 2, 7), (4, 3, 0), (4, 6, 1), (4, 7, 3), (5, 0, 1), (5, 1, 3), (5, 2, 4), (5, 3, 7), (5, 4, 0), (5, 7, 2), (6, 0, 5), (6, 1, 4), (6, 2, 3), (6, 3, 1), (6, 4, 2), (6, 5, 0), (7, 0, 2), (7, 1, 5), (7, 2, 0), (7, 3, 6), (7, 5, 1), (7, 6, 3)]
def extend(s,core):
    E=set(core)
    def put(p,b,x):return 16+4*(5*p+b)+x
    for b in range(5):
        def tr(y):return put(y//4,b,y%4)
        E.update(tuple(tr(z)for z in t)for t in core8)
        for j in range(8):s[tr(j)]=tr((j//4)*4+(j+1)%4)
    for p in range(2):
        for a,b in permutations(range(5),2):
            c=3*(a+b)%5
            for x,y in product(range(4),repeat=2):
                E.add((put(p,a,x),put(p,b,y),put(p,c,(-x-y)%4)))
    for d in range(4):
        for a in range(5):
            b=(a+d+1)%5
            for x,y in product(range(4),repeat=2):
                E.update(permutations((4*d+x,put(0,a,y),put(1,b,(-x-y)%4))))
    return s,E
s=read_cycles([4, 2, 2, 4, 4])
core=decode(s,"""
..E43C9DA58726FB
8..EAF490CD6B375
79..B6F0C1E58A4D
.54.F1CAD728E9B6
18A0..3E7DFC6B29
A3FD..EC6B029187
4B9F0A..2E53D81C
2D058B..EAC43F91
FCB76D24..1EA530
EF36C2DB4..15708
97DC2385F0..1E64
D45A9E13.F6.70C2
6E89170234BF..5A
CA6B785F12490..3
B6C8D9A1537042..
5271E0B8963D.4A.
""".split())
h,v,d,counts,arcs=report("sat",*extend(s,core))
assert h[0]==v[0]==4 and d[0]==53 and counts[0]==6
s=read_cycles([4, 8, 4])
core=decode(s,"""
..B65E39CF427A8D
4..90AFD63C8EB57
7A..98405B1EDFC6
.58.61DE2CF4A7B9
1FEC..8AB67D2093
A3F47..20EDC981B
B940E3..FD8512AC
2DAB1C9..5EF6304
D43EC27F..B0516A
8751DFC43..6BE20
627F89ECD0..3541
CE0D.621A73.89F5
E69AFB034251..78
FBC8A71594630..2
5CD730B81A2946..
98652DABE107.43.
""".split())
h,v,d,counts,arcs=report("4_6",*extend(s,core))
assert (0,4,8) in arcs
s=read_cycles([4]*4)
core=decode(s,"""
..769B32DE845FAC
4..5037AFCED6B98
76..8D10EBCFA459
.54.21AE7FBC896D
193B..CF0A2ED687
F3D1B..8A749E2C0
82A0C9..51D34EFB
2F0E.CD.9568BA31
BECA67FD..302514
6DFCE8054..731B2
EC68DF2934..1705
54ED109C.6F.732A
9B87FAE32051..46
C89FA64B12750..3
A75432B1CD0698..
DAB95E846312.07.
""".split())
s,E52=extend(s,core)
h,v,d,counts,arcs=report("full52",s,E52)
assert (0,4,4) in arcs and all(d[z]==52 and counts[z]==6 for z in range(4))
assert all((h[z],8+z,z) in E52 and (s[s[h[z]]],z,8+z) in E52 for z in range(4))
assert all(s[s[z]]!=z for z in s)
for tag,grid in [('ab',{(a,b):c for a,b,c in E52}),('ac',{(a,c):b for a,b,c in E52}),
                 ('cb',{(c,b):a for a,b,c in E52})]:
    packed=int(re.search('^def '+tag+r' : Nat := (0x[0-9a-f]+)$',src,re.M)[1],16)
    assert packed==sum(grid.get((a,b),63)<<(6*(56*a+b)) for a,b in product(range(56),repeat=2))
assert s=={a:4*(a//4)+(a+1)%4 for a in range(56)}
print('full52 all three packed projections match Lean, H degrees',[d[z]for z in range(4)])
s=read_cycles([4, 2, 50])
E=decode(s,"""
..5432LodjQJGUXnYMeW78k96TIqihORBKCmsDZfNFtPSAcpEVgHrbla
4..5039ZatUFpeQRCfAYGmcXEbHkJM8WhsOTSgLqVlPoD6BdjNIi7Knr
54..10fYcMmEsNPXVBq6nIThjkLCpgKJSadDF7WebQUAROGHZoirl9t8
.54.21FkCBphPMbi7afVd6eHsKWAcGjLIQNJtYoREmTSlUnrDOq89XZg
1230..QgZinPjWGBeXJSTsoEALmUqpdF6NaVHK7Dc8IYb9rfOMRltkCh
2301..diGespkTgKlWMB8S76m9ohOHVnYEUjDcfbZXrRAJqaLtPFINQC
RHfN8k..hGclMEtjg3iAs21aP0nIeLY9mpJ5drKFoDO4QqbCUSWVBZTX
rt6LJPl..pFiSKjeqOYm5gsDH1h9Xbc0QG2dfWUnINR3aVC4kAMTZEoB
chYrFlEH..ZL5kVAij3bIPRGnX4KDqateToB2sOmQUJW6dMSp07CNgf1
bNPshGX8j..RmL213JVQeWSglq0HIB7EOncF4pdoiZKtf5DTM6rkaCYU
hdK87SIEUb..i2RlaVX0kfO3pWT1HFZ6rPgtLo9CYsGnjNmJQcDq4e5M
dYRSLT4O6Vr..1a5DoEqp7bWG3sPn2HkglA80ehXmM9ZIQitFKcNJjUf
Y796gqGdFaeb..fMnhZ2AXKIW8NBtPkijOr3lV0T5pLU1oEcHQs4mJSR
ijAqTdZG4kX07..tp6QUgVY1MsrcNWFf9Cb2O3HIRam8olSB5JKhnLeP
M8JjYZrqXH2mal..09BOohVU76cdQDIpseKkbinN3ASLGtP5fWT1CRg4
Df8nemoRJ1Skgph..Crabc4A2IUtE73Q5BLs6jP90YNHOTWiqXZMKldV
g6deWCB0qo8Xbt79..KsFrZJcfaMTjAmk2hNinpVU43OLEQ1YlSPDIR5
AUbJdgDK9EWOFfo2X..GYtjqVc58L4psiZPnC0BMa3k7mS1NrTQeR6hl
TDMHiUmVrRo18qSstb..ZCW4dY6nBAPaFfGpE5Q7g9ejkLlh03NX2cKO
oljWZFASPhHrc6eYB1U..GDm5p9NCQfOR40qVkt3niXdsMgE27abT8IL
nFpfciWbmqa4ABC8ZeSN..ltgVdjUs62EoD73P5O1TQkM0RIhrX9HGJY
HiqYs90ApPgNfOTdWn2cV..KFe75aCJlDbRQ1mS6tB4r8kZXojhIU3EG
Larhno1P2AbeKFqDRUGtSi..T4kgfO5CZmpl7dYjWJ6QBXs9VI30EH8c
KRXAoJaL05VdtS6bIr4lQ9B..Fpe8mihc3MHg12Pk7WDCZfjnGUYsTqE
XIa9fnghTdYS1cBJANRKtZmp..qb7EC4lk3LM6DisoHVrWFQ82jG5U0e
qbBZaXKF1DMTOYrg4cN90dh7L..olURI3jtC8HEJS5s2VmpGei6fWnkA
CJkBI6V4Mn7s0GdO9iD5mqEL8j..KN2eaSfoPh3trbAlcgHU1ZFWYpXT
9QUoXWepsN6qD03GjEPHiYgFbCK..cLrMd1IBl8khnZftaT7A54JVOm2
BeORpaMst7jf2QiLkmnEr3GPYdZl..hg1c9UqIX4H6b5NKVoJCAD80FW
VX7iOjcleKCGL8IfPd04qopnRM3Jb..A2hQrmZaS9WE1YF6sNDt5gBHk
WBeESbHQgJL9Nhpc5P78jRCZDnfYGd..AIqiXtk1O2aT0rKM4Fls3o6m
ECoc9HqNOLGYJIl3M4aXhpnSQRtsmKe..r7PkTgUf0jFdB56i812bADZ
6rZlVcN5igTQU7YSLDoCE1IBaGF02etq..kfKMJAPRp9ns483HdmjhOb
pgStkrU9f2O7l5N4HIWjC08R3EV6siGKT..cQAmZJqoMFhePa1BnLdbD
f9FTKBsjHC12qdJQmSprO5X047l3WVDcni..R8MGAIheUbogPaLEktN6
GVEC6DYeo4B3hPsqTK9f2bN8StArgnl7LFj..Q10pkMJHROmWU5dXicI
QnTXjVpCEItKYsU6SZmFPNqleDg245oGf1ih..rLMd8B73JO9k0RcWAH
UEVaAs7MnfN5IZLkdF6P3OQoKiGWh19YC8TXe..rlgD0J2tqRBHjSm4p
PoiVl72TbS4ZrmWHU5kLNeFsJBCXARn3G98MpO..qK1Igfh0tEYa6DjQ
smgFEAnDVUljHbMo8YCkfBiQhJX753rNpt4SIR6..cqaZG9KTL2OP1W0
tcWKqLjmS6daZJ8NQT539nPOkhE4rogDHMlbYFIB..CGp1XAsRVU02i7
NSHdtpkURO3c64m0Esle1aArC5iLZJQTPYIKnqFhj..XW82DBbG7MV9o
JsmGbMPnYWDI4RkrctjoaHf2iZeT6XEBqAF0NClKLO..97UVdp8Q153S
8pGmPeCrWXqtEV9ZJkbgDl5TIQ2a30Mo7UH1j4RsBSn..cAF6YOKdfLN
OZhbB85WDQIM9r4Co2LncA3kXlSfVa1dUHmRTEqg7tFN..0YGPJ6espK
mPt7UK3fLch8QnFIrldR6E0i92MOoYB54DZeWGNpXHVqT..bSsCgAa1J
aqQIrOh2BTJV39nm18cpRMUfZNjGd6XHK0WgASe5DLisEC..74btoYPF
ZWLDCfTIks0HVoOpbq17BQJcrg8EFtNMXRSahU4YKj562n3..9eAiPGd
IkCgMR83NYfoTHKUsQOil4adqA1Djr0Zt6eGJXV2FEBb5PLW..pchS79
7OskmQbcI35DWa1TKLgZHUtj0rRFY94SJVE6GNA8ChliPpdeX..BfM2q
jAIMDER150k6e3H72gtTXJdbfaOi9ZSPNqsWUBClGrYmK48Lch..FQVn
FGNURYOtKmiCnjAWf0hM4Tr51HBSPlb8oL6E9JsQ2VdcXDIZgek..7a3
kMlQGNSJAFRnXi0V67shUD9CtoYp1fmb8g5OcLTW4P2KeHa3IdEZ..Bj
eKnONtJalZEgdX5PhATDMF2VUSbmk8W107B4ofjH6Gcp3IYRCq9LQ..i
SLDPHIiBQlKURAchNp81Wj6YomJZMkqXd5V9r2GaTC0E4e7nbgf3OF..
lTcpQh.X3rPWogZaORFdLkHeBUDV0IsjbJnA59iE817CqYN2KfmSG4M.
""".split())
h,v,d,counts,arcs=report("ring1",s,E)
assert arcs==[(0,4,2)]
s=read_cycles([4, 4, 4, 44])
E=decode(s,"""
..76Mo329dBjPJGUHCXgYnKFeWpitR8Ah5ISmsDOlcZ4bfLTarqQNkEV
4..503oemBE9jbigS7GLaHkZcTWfNFArsDqhJRQUtK6pYVdCOPXMn8Il
76..Sh10GAZ8l4qpDKe9fYnmkcgE5otHTbBUdIisXCPFJNWLrRaOVMQj
.54.21OLAK8EalbtfZF6nRpcIGmq9DSYQrNjsVdXPiT7oBHgUMhJkWeC
1k3e..BAqn76cdpHLSOjZGbTR8I902lsJiKDhUYtVXoEWCPNgaFrQfMm
d3q18..947jROtm0Msch2QZHLkiCAfpESFVbGPneJaNWBglrYUKXTIoD
f2T0BA..PC54HZtYjLkqpSWRD1nUEKsi3adQeclVN9IGM8JXFbrhmgOo
2Y0X.98.65qHgASrQVlRBW1ihtkpedaGNoUnTmIfDFs3ZbOPEjCLMJKc
aVBA5i7o..32DK0cNg4eXkjEtmLPblHQdRTJ61frIOCnFSYsGpZUWhqM
8BaLJ7250..16iYdsbDMOteKEUGgCpoRZIjXkr3hfNWPq4nFcVlHSQmT
GT98i60432..L7FmZIJreshQSdXonECcPtHpjqgMObVk5WDUNKYlfaR1
A95R6a4W.10.m2QNJXntIEHsjpMLTOKdCercfkVlhDqog7SYbG3PZFiU
NoSMZmqVJpIY..nOX1KlWjF4HL0AfUB2Ek5d8ht9crReaQ63sgTi7bPG
9ClUF8MiWXfqQ..jOmTdog7BsNZtYHV6bpcI1GPRnh2L0rAJ34ke5KaS
pXiWlgkOLmCGNT..tUbQhId1Vqc6jP0f53AMo8en9RB2rH4aSZ7sJYDK
tUoDpYPEiSHbJh9..rCkLTq2WeRVOaI47sn1cdj0mQ36lX5MK8gfAZNB
gimkPcTMRaWC4e8V..L3lFOSK9j1Q6fIB7hrXoNJ5ndqDEUpZtAY0s2b
ObcVoMXj7kL0FsAZp..GCDgdaRBrKYW86QEtneUT4S9mf1iqh3PNl2J5
F7ZGYfsTliMkUr32KE..4dthbHD0VjqXgBOaPLSN6A19meC5QWR8ocpn
MANdg2RlpHo3Wm1nT8a..fGr0bqBUeZPYj9kSi4Ds65QXhFcLCE7IVtO
T8hnesdcFbXoMfJQgDZ7..Up4E9maiGBHqSOrjWPCIYlR31A56V02tkN
EFrqnCGhNsctKOfbeQ5XP..Wpi37kJg0jdlR2So6ZUaD1Y8mVA4IHBT9
WrE7OZj12VbKhpTlC0maFq..YXUIiGDe9go4t3JB85QsncfRPHSdLA6k
YpPETLnCoWUedcIX0B75D28..sShrV6KafZ9q4FmQMJjGAt1RkHbg3li
nQJsXqtZUMKWb92iERfpdmC8..lG671o0SDAL5BFYHrT3aeVjcNkh4gI
kcIhmnEX5rlaYgB874MKiZD0A..sp1bqRC6FOtG3TWjfSLN9oeJ2dUVH
PIGmqkLNEUDgs8joVnSH63T710..FX2J4OtfCYAZMlKbpdre9icBa5Wh
IZdp1QcmX6af3jLGbNqiMUBJFoY..hr5DKksgWHA270tTOEnCl8VeP94
JqUCRpgasIVlk0M369Y2mhPtiB7j..OnLEbeDQ54HG8rdFoKf1WZXNcA
QmAIrKNHV4JO8olhBYRfGe6PqntZg..71L3W0D9kFsEMc2XbdSjCip5a
XhfbWJp3aetTESgPck0nAMsYo64lB9..qZFLNOCHrjiK2mR78I5D1GdQ
BsH9DSZqnfpUTk74o5gY3aAb6QNdJMR..lCKEXrI1mhiOGcjeL2tP0F8
oEjNGtCUgYPMZ3hqipdDrblaTIJkm57F..s6AK81R2cHVn04BQ9SOefL
slpodEVnOTNSqUrIkPj8R7Qefh5DctibA..2KB1GWJHa49mZMF6g3CL0
SjFTKWIfDcehALsaPM9m06JVrgH54bQOoN..R27CUBXdkpGtnEi18l3q
rGeiHlb8Q0kpXR4s9JUSEP5DCMF2d3LgcYW..nKqBotO7IVhAN1m6Tjf
Re8ZQTYPkJFD0IcSnlpVUNr534fKHAhCi9gE..62odO1tsMBWqmjGLX7
mMR4VNrFZj27iBHJAtsPqC0Ugl6WXn5Tf1eo9..La8pSQKhGkOIEDdY3
bfCgajJIKZSirNk9438sVOmAQ51MWqYhl6R0Up..ELGXetBH2oDTFn7P
LNWtfrHbjDhX1a67IAiCgo4lnJ8YGZmSOMQTVFR..3kcsP2E05UqK9Bp
Dg6ckO9BhLmNIQRWYqPF51VXdAsSM8JlnTp3iHEo..4CKUa072tGbjZr
5DKOABlpcFsPSYVC2T1UtiX9Jroe3mMaG4L7HNZbk..R8qQWIh06jEnd
jHnBUIfRto1rVqdT5FEb9lS32aAOPL4mKJ8NYZspGk..C67QXDMWci0e
qKbPNVSk1O6JGWURlc2E79Ynm3aXLCdpM04HIATQjgF..DsftBe5ro8Z
U4gQEeDtYhOd5HWfroAN80R6P7bTqckLIG2l3JMapVnZ..KS19sFBmCX
eOQlIUiYMgnLoXa1RfBWN83CZVrbD4P9tmJqp60KAE75H..2TdGcsShF
CLtfcDKsSGdneEPM1aroQJNI5F287WjZmh0VB9Oi3qUY6T..pXbA4RHg
6dsYbHADINiZ91CKWeQOkcfGMjhnorX3F2aP5gL80pSVEJq..TB4t7UR
ctMSsXeKdPGF25oLUhW4HraqBYV3lI9jp8igQCk7b0DNAZTO..fRE61J
ZakHC0WdTQrs7Me6qjt1c4If92KFhBNDXVm8blpYSPLAU5giJ..3ROGE
HROJhGFSrlQmfVNka63TjXiL8Kdc1snteUPBWE25g4b09MZIq7..CDAY
KPXa9dmrCtgVnFZe3O6BS5ojUfT42kc18AMG70hELYlJNRIDisQ..HbW
lJVj3bUGeRYQpPOAhWNc1B2gXZCHs0EMkn75FTaSitm8Io9dDfLK..46
hnLFtRagbq4cBG5DmiVZTAEo7SON8Q3kUPfClMXWK1eIj0p6HJd9Y..2
VSDrjPQJfET5R6KB8dh0bpckGCeaINFW2H1iM7mgqZAULl3o4YOn9X..
iWYKLFhQH3RI.nX5d2oAsV9OlDEJZgeNrcGm4fqj7TMBPkb860paU1S.
""".split())
h,v,d,counts,arcs=report("ring3",s,E)
assert arcs==[(4*i,(4*(i+1))%12,4) for i in range(3)]
s=read_cycles([4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4])
E=decode(s,"""
..76CT32UOmgModjQl5FpSDJWiqNXEfKcabnsRI8LZ4Y9PAGheBHrVtk
4..503oVYLn7Sh8QZa6DlEbes9JfgdOpkNqTAjmiGUWFPcBKRXCMHtIr
76..Wk10NHLUiampgEbYVcPnjB9ZehAClMGIQ4tr5TSDoKRdF8JOfsXq
.54.21bNlmQZg6XkWji7EYdAI8BpGHKFJ9rhfTLUntoPcaMDeOVCsSqR
1W3Q..BAkb76tmKZsCYegT0O8jnlcaJhqGFoipMPrN9UHSdIX2RVEDLf
g3Y18..947SeaiLVfZtBmDslohF0kcdPpCIQEJjNWGnqTrH2bKXROAMU
m2c0BA..dh54UeW1tplniaIsTZGYFg3HfQMkqEJLRrjCS8oOKP9XVNbD
2q0n.98.65YbfJZLpATOhUiXBe3EDkcWo1StjQKINPmsVGgMrFHdaRCl
eQkh5P7i..FEbtBAlSVRoW2a6XsH4LI0OjnmDKpTC1qNJMG3dZrYUcfg
UhGpI7n5C..D8B1KLrQgflmdYc4SR3eqPoNikWEsZV0bFHt6aTO2MjJX
cT5SU6I4FE..1Y98RVPtnmhWfMKCbepG27ja3LrldDQosqOHgiN0JXkZ
OYZE6N4b.DC.A9Tlq5r3JXg01atV2GhisHoPmFnMkKR7dILSQfWecUjp
kgWmHcYT9QBP..JIjbFEAraiNpfth8o6GOeMln02Xs1Zq4UV7RK5LdS3
RAS8gXfY1Bq9G..HCFjWrIl73426mMLnKesd5top0QaiUVcTZkPJNhOb
6OHdiSr3TAX8JI..VcDCbtGoZ571alQkgfpe0qshURKn2LYmW4MjP9NB
NIqfTVOQAc8p.HG.EDsU4ne39tXgLbmajS6RZ1lko72BMY0r5JhKdPWi
8dUXkEmPQnofDLFB..NM05JIgYlWqj2eh63p4rV9OiAKbZ7tCSsc1TRa
WjVURbdfrZNTPFpDK..LGJYk2l6on0q4im85Xe371ctShCQ9sEgBAOaM
PUmbeDSjXrRWZEqCNM..khHGiApdot530B96n2fV748QagTsYc1LFKlO
jMDkre9oa01QE3C6.LK.IHAqUd8mlnisRpONtV7SBFT2ZXPbf5Ygh4cW
nGo9EjTXptbcrlgiHdJ2..RQk6NMPWYfmh0DVsA14C5O3FSaI7UqBZe8
bRCrsgqSEWVkp1At0J4HO..PKNd5jZFlBniG2Y6oI9c3XQefDhaUTm87
fibJAaDsc63YeSoTPI1GRQ..0ELKdpngtl5VrkqXjmB9OUZ7HW2F48hC
VJiRFdcWhpg06XU2IqGk.PO.MLj97sbZ8DlroC1BSA3HtmE5TYeaQf4n
tpXYGZEFM2lSIshrkoc8LqNj..VU5ARQni137DHeba6mKTJCB0f9gWd4
ZVnDfHpl0gWhqj3seiaA9NELS..TOR4orK21C5BmYXMJItbFUdG8k67c
deJlSIHBbFc5kraXTfWo7MjKVU..0mPOC4h9g8YnsqZpG3NA6tL12iDE
YXpCqsFDIjrnmZl0h4obMeKV.TS.QP971tUgNHWEJ3G8Ad6c2aif5kBL
Qle43hNrjfGXHOIg96Bda7kFPqRc..ZYM8VULi5tmos0n2KpECDWbJ1A
oEgBdtCaniDrLqkf82es396plR5PW..XSVcFGmNZHO7A1J4hjb0IYMQK
KmAoNfX1eaPiW2MRFhn9j0t8GQrOZY..HsTSBIkD6LEl45CJcqb3p7gd
J78jtigLsoManPbecmR4qd5BQCO2.XW.UTkfpl9FEHrGD631NAIhZ0KY
S9j71nApfKIH38ibrUgPsGoRCDmJTOVB..dc6MZYF2ktQeq0LNE4la5h
GHEIMLQtqC6mhdnO3KSj8FB9cs07pVrTa..bWZgRA5J4fD2UP1klieoN
iKNAQmkJOlEtjg0nos35Dpfha71qIUBSdc..86XWVMCRrb9PGH4TeL2F
CodgPJsImR23VKfc1nphHOqDekijUrSt.ba.YX4G8lNTB05QML7A6EF9
rN9VLo2qDsTFKQR5YkUpCi1fn3MeEJljX0Z4..hgtBdc6OW8AIS7GHmP
9SOGKWMC5Ipq0k7J41hV6BTgErHi8Ft2DZmXe..fadULYsnNlQ3PRoAj
HfTZ9lGKRXOs4VeUBQqSt1pmF2CkNo6AEYJWhg..Pnba87rL0M5Dj3iI
hn6ilQjHG4kMRUNPO32ZSoXEmFgBJIsLY5WK.fe.cbpr718q9VAtDCT0
XFRKJ2iMtqU1o4OaDNmrZjWTpVYnHBCILPEsb3d5..lk0Ahg8GcS7Q96
pDaLoKtU2Y0CsMrNnOZlP435JmcA9qk1FE78HdRbi..jehVXSBQGWI6T
ACPWmqKdHTJRXn2MU79iYVS6tGoDs40rbFLjOcQalk..Npfe138ZIBE5
5BKFX0ZOV1to2pQ9mRkqdCnYLWE3r7NM6IPAcSaH.ji.gfs4JDTb8lUG
EsLaZFPn7N4JcTtmbYM6BR8C51WrKQGdA2DqS0O3fIhX..poVUlk9gHe
BcMTpOREoUs29bYWae805g7tDIZLCK1N3r4HJAFQqhPfm..nild6XGVS
aPsHDBh8WdZVNR5qMXfm12USrbI4A9EcQLtOK7C0TgYepo..36jinFGJ
F4BMcULhPVfIdW63X0ENTACr7oDst1a89qK2ROGJgpe5.nm.kjZQSbYH
DbIPVG0c3kiOQ74S6TAX2Zr1qJahMfg5eUHBFN8K9ELdjRlW..tsCYpo
TZFOYCURg3eK5NsG2tL1cbV4Hfk8BiD97dAJIhS6M0XWElajq..rmpPQ
laQNhregZSdGB0jYA97TX8Fc4HUIf6MbVRCL1P2q3JOEWkDits..K5nm
L8ftaMJGSPjNY5ch7W0Kes42dgbF3CXRIAQlT9UOD6H1kEiB.rq.onZV
MLtsjYVZiGhlOfHodgXQWkcbA0ea1D8m5JR7PUT4KSI6CBFEn9pN..32
qthebRlmLMadTcP4SBCfF39HXKAGY27JNkgEUoijQ8DV5WIZOp6n0..1
IkrqO8aeKJHLlAS7iPdcUfQZbnhX65jETgB09GDCpWVMRN1Y4oFm32..
srlcnpWkJeKj7GVd58OaQ6ZUhSTbiNHD43fCMBPA2YFIL9XRogmE.10.
""".split())
h,v,d,counts,arcs=report("ring14",s,E)
assert arcs==[(4*i,(4*(i+1))%56,4) for i in range(14)]

def host(degree):
    N=build(degree)
    def mu(a,b):
        m=N[a]&N[b]
        assert len(m)==1 and a!=b and b not in N[a]
        return next(iter(m))
    tot=anchors=0
    copies=Counter()
    # Use actual vertices at each of the three roots, rebuilding each view.
    for x in range(len(N)):
        for i,u,v in permutations(sorted(N[x]),3):
            R=N[i]-{x}
            U={r:mu(u,r)for r in R}
            V={r:mu(v,r)for r in R}
            s={r:next(t for t in R if U[t] in N[V[r]])for r in R}
            j={b:a for a,b in s.items()}
            def raw(y,r,A,B,C):
                l={a:z for z in r for a in N[C[z]]-{y}}
                return {(a,b,l[mu(A[a],B[b])]) for a,b in product(r,repeat=2)
                        if a!=b and B[b] not in N[A[a]]}
            E=raw(i,R,V,U,{r:r for r in R})
            assert turn(E,s)==raw(u,R,{r:r for r in R},{b:V[j[b]] for b in R},U)
            assert turn(turn(E,s),s)==raw(v,R,U,{r:j[r]for r in R},{r:V[j[r]]for r in R})
            assert {(b,a,c)for a,b,c in E}==raw(i,R,U,V,{r:r for r in R})
            h=test(E,s);anchors+=sum(h);tot+=1
            for z in R:
                t=s[z]
                if s[t]==z and z<t:
                    w=[i,x,z,t,u,v,U[z],V[z],U[t],V[t]]
                    assert len(set(w))==10
                    assert {(r,b) for r,b in combinations(range(10),2)if w[b] in N[w[r]]}=={
                        (0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),
                        (4,6),(6,9),(5,9),(5,7),(7,8),(4,8)}
                    copies[tuple(sorted(w))]+=1
    assert all(cnt==60 for cnt in copies.values())
    print("host degree",degree,"ordered readings",tot,"records over three views",anchors,"copies",len(copies))
host(3)
host(7)
