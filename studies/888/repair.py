"""Reconstruct external neighbours and check the integer deletion certificate."""
if not __debug__: raise RuntimeError("Enable assertions")
from pathlib import Path
# Extract the two cyclic neighbours on each axis from Study 887.
from itertools import product
from collections import Counter
def records():
 for j,line in enumerate(Path('seed.txt').read_text().splitlines()):
    r,c,b,k,l,n,m,o=map(int,line.split())
    for t in range(25):
        if t==24:continue
        pairR={6+t,31+(t+b)%25}
        pairC={6+(t+k)%25,31+(t+m)%25}
        if o&8: pairR,pairC=pairC,pairR
        yield 25*j+t,(r,c),pairR,pairC
D=list(records())
X=set(range(6,56))
def free(T,axis):
 A={(i,j):X.copy() for i,j in product(range(6),repeat=2)}
 for _,p,r,c in T:
    q,y=(p,r) if axis==0 else (p[::-1],c)
    assert y<=A[q]
    A[q]-=y
 return A
def cols(c):
 return [(c+x)%6 for x in (2,3,4)]
def dead(A,r):
 return {c for c in range(6) if not any(A[r,c]&A[r,t] for t in cols(c))}
def code(S):return sum(1<<t for t in S)
def actions(A,r,axis):
 K=dead(A,r)
 z=[]
 for j,p,R,C in D:
    (u,v),q=(p,R) if axis==0 else (p[::-1],C)
    if u!=r: continue
    z.append(code(K & ({v}|{i for i in cols(v) if q&A[r,i]})))
 return sorted(set(z))
def tiny():
 ids=[0,9,164,169,314]+list(range(600,624))
 F=free([p for p in D if p[0] in ids],0)
 assert 4 in dead(F,0)
 return [sorted(F[0,4])]+[sorted(X-F[0,c]) for c in cols(4)]
if __name__=='__main__':
 print(len(D),tiny())
 for a in range(2):
    A=free(D,a)
    for r in range(6):print(a,r,dead(A,r),code(dead(A,r)),actions(A,r,a))
def validate():
 import json
 charges=json.loads(Path('charges.json').read_text())
 occ={}
 demands=[]
 for a in range(2):
    A=free(D,a)
    for j,p,R,C in D:
        (r,c),s=(p,R) if a==0 else (p[::-1],C)
        for u in s:
            assert (a,r,c,u) not in occ
            occ[a,r,c,u]=j
    for r in range(6):
        for c in sorted(dead(A,r)):demands.append((a,r,c))
 assert len(demands)==len(charges)==35
 loads=Counter();prices=[];out=[]
 for (a,r,c),(w,L) in zip(demands,charges):
    z=dict(L)
    assert len(z)==len(L) and 0<=w<=72
    assert all(isinstance(k,int) and 0<=k<850 and k%25<24 and 0<=v<=72 for k,v in L)
    loads.update(z);prices.append(w)
    cases=[]
    for t,u in product(cols(c),sorted(X)):
        J=sorted(occ[a,r,i,u]for i in (c,t)if (a,r,i,u)in occ)
        assert len(J) in (1,2) and sum(z.get(j,0)for j in J)>=w
        if len(J)==1:J.append(850)
        assert J[0]<J[1]
        cases.append(1024*J[0]+J[1])
    assert len(cases)==150
    table=sum(v<<(8*j)for j,v in L)
    out.append('  ⟨'+str(w)+', '+hex(table)+', '+str(cases)+'⟩')
 assert sum(prices)==1013 and max(loads.values())==72
 print('ordered demands',demands)
 print('integer prices',prices)
 print('tests',len(demands)*150,'price sum',sum(prices),'max charge',max(loads.values()))
 return 'def events : List Event := [\n'+',\n'.join(out)+']\n'
if __name__=='__main__':
 assert __debug__ and len(D)==816 and len({j for j,*_ in D})==816
 assert tiny()==[[20,53],[20,29,44,53],[20,25,48,53],[20,53]]
 J=[0,2,25,183,332,52,216,500,75,227,390,117]
 A=free([p for p in D if p[0] not in J],0)
 assert all(not dead(A,r) for r in range(6))
 print('row-only test passed after removing',J)
 assert validate() in Path('P888.lean').read_text()
 print('Lean event data regenerated')
