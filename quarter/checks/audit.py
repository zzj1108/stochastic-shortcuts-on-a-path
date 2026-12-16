"""Two exact audits. Use Python 3.10+ without -O. No solver or Lean required."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path
import re
from integration import cost, energy

root = Path(__file__).resolve().parents[1]
centers = (174771,174771,281289,681191,832689,832689)
words = [''.join(w) for w in permutations('ABC')]

class Poly(dict):
    """Sparse integer polynomial with sorted tuples of indices as keys."""
    def __add__(a,b):
        r=Poly(a)
        for t,n in b.items():
            r[t]=r.get(t,0)+n
        return r
    def __sub__(a,b):
        return a+(-1)*b
    def __mul__(a,b):
        if isinstance(b,int):
            return Poly({t:n*b for t,n in a.items()})
        r=defaultdict(int)
        for t,n in a.items():
            for s,m in b.items():
                r[tuple(sorted(t+s))]+=n*m
        return Poly(r)
    __rmul__=__mul__
    def __pow__(a,n):
        assert n in [2,3]
        return a*a if n==2 else a*a*a
    def at(a,x):
        def prod(t):
            r=1
            for j in t:r*=x[j]
            return r
        return sum(n*prod(t) for t,n in a.items())

G=[Poly({(i,):1}) for i in range(10)]
P=[sum(G[:i],Poly()) for i in range(8)]
H=P[-1]
def tail(x):return 12*H*x**2-8*x**3
def mid(x):return 6*H*x**2-3*x**3
def pair(X,l,r,x,y,z,s):
    # Expanded corrections as in RawX17 and RawN17, multiplied by 12.
    if X:
        q=8*l*r-6*(l+r)*s+4*(l+r)*(x+y+z)+5*s**2-5*s*(x+y+z)+x**2+4*x*y+4*x*z+y**2+4*y*z+z**2
    else:
        q=4*(l+r)*(x+2*y+z-s)+2*s**2-3*s*x-4*s*y-3*s*z+x**2+4*x*y+4*x*z+4*y*z+z**2
    return tail(l)+tail(r)+mid(x)+mid(y)+mid(z)+3*s*q

def parse(s):
    seq=iter(re.findall(r'\(|\)|[^\s()]+',s))
    def read(t):
        if t=='(':
            parts=[]
            for q in seq:
                if q==')':return parts[0] if len(parts)==1 else parts
                parts.append(read(q))
            raise ValueError(s)
        return int(t) if t.lstrip('-').isdigit() else t
    value=read(next(seq))
    assert next(seq,None) is None
    return value

def audit(w):
    edges=[(i+1,4+w.index(c)) for i,c in enumerate('ABC')]
    S=sum((tail(P[i])+mid(P[j]-P[i])+tail(H-P[j]) for i,j in edges),Poly())
    U=tail(G[0])+tail(G[6])+sum(map(mid,G[1:6]),Poly())
    T=Poly()
    forms=G.copy()
    opts=[]
    pairs=[]
    for n,((i,k),(j,m)) in enumerate(combinations(edges,2)):
        c,d=sorted((k,m))
        x,y,z=P[j]-P[i],P[c]-P[j],P[d]-P[c]
        opts.append([x,z,y] if k<m else [x,z])
        s=G[7+n]
        forms.extend(t-s for t in opts[-1])
        pairs.append(pair(k<m,P[i],H-P[d],x,y,z,s))
        T+=pairs[-1]
    forms.append(P[6]-P[4]-P[3]+P[1])
    scale=10**30
    target=scale*(9*S+3*T+U-84*H**3)
    target+=(627445*10**22-(scale//20 if w[0]=='C' else 0))*H**3
    for x,n in zip(P[1:7],centers):
        target-=(scale//(2*10**12))*(10**6*x-n*H)**2*H
    source=(root/('Cert'+w+'18.lean')).read_text()
    def get(key):
        return parse(re.search(r'^def '+key+r' : [^=\n]+:=\s*(.*?)(?=\ndef |\ntheorem )',source,re.M|re.S)[1])
    stats=[0,0]
    def expr(node):
        if isinstance(node,str):
            if node.startswith('part'):return expr(get(node))
            return P[int(node[1:])]
        op,*t=node
        if op=='.var':return G[t[0]]
        if op=='.add':return expr(t[0])+expr(t[1])
        if op=='.sc':return t[0]*expr(t[1])
        if op=='df':return expr(t[0])-expr(t[1])
        if op=='.tri':return expr(t[0])*expr(t[1])*expr(t[2])
        if op=='.sos':
            i,n,u=t
            assert n>0 and 0<=i<len(forms)
            stats[0]+=1
            return n*forms[i]*expr(u)**2
        if op=='.mon':
            i,j,k,n=t
            assert n>0 and 0<=i<=j<=k<len(forms)
            stats[1]+=1
            return n*forms[i]*forms[j]*forms[k]
        raise ValueError(op)
    ideal=expr(get('vanish'))
    delta=target-expr(get('witness'))-ideal
    assert not any(delta.values())
    assert set(delta)==set(combinations_with_replacement(range(10),3))
    print(w,'coefficients',len(delta),'squares',stats[0],'products',stats[1])
    return edges,opts,forms,S,pairs,U,ideal

def crosscheck(info,coord):
    edges,opts,forms,S,pairs,U,ideal=info
    sites=(Q(0),*coord,Q(1))
    layout=tuple((sites[i],sites[j]) for i,j in edges)
    x=[b-a for a,b in zip(sites,sites[1:])]
    x.extend(min(o.at(x) for o in ls) for ls in opts)
    assert ideal.at(x)==0
    assert all(f.at(x)>=0 for f in forms)
    assert S.at(x)==12*sum(cost((e,)) for e in layout)
    assert [f.at(x) for f in pairs]==[12*cost(e) for e in combinations(layout,2)]
    assert U.at(x)<=12*cost(layout)
    return energy(layout,Q(1,4))

def main():
    tags=[0,4,7,20,25,69,132,227,324,395]
    assert len({sum(i) for i in combinations_with_replacement(tags,3)})==220
    print('All 220 index sums distinct')
    info={w:audit(w) for w in words}
    # All weakly ordered oriented six-tuples on the quarter grid.
    n=0
    for X in combinations_with_replacement([Q(i,4) for i in range(5)],6):
        if X[2]-X[0]>X[5]-X[3]:continue
        for w in words:
            crosscheck(info[w],X)
            n+=1
    print('Oriented quarter-grid layouts checked',n)
    for t in [(1,2,4,7,9,13),(1,3,6,7,12,13),(0,0,5,5,8,14),(2,4,4,5,5,13)]:
        for w in words:crosscheck(info[w],[Q(i,14) for i in t])
    print('Additional layouts checked',4*len(words))
    bound=Q(47998431481583441913928919278961370553,192000000000000000000000000000000000000)
    cut=Q(2499918307,10**10)
    assert bound+Q(6,10**11)<cut
    assert 2*(768*(cut-Q(1,4))+Q(627445,10**8))==Q(8552,10**10)
    for ns,den in [(centers,10**6),((174770954648,174770954648,281288827615,681191163258,832688881121,832688881121),10**12)]:
        X=[Q(i,den) for i in ns]
        costs=[crosscheck(info[w],X) for w in words]
        assert len(set(costs[:4]))==1 and min(costs[4:])>cut
        assert costs[0]<=cut
        print('Trial denominator',den,'exact energy',costs[0])
        if den==10**12:assert costs[0]==bound
        else:assert costs[0]>bound+Q(1,10**14)
        layout=((X[0],X[3]),(X[1],X[4]),(X[2],X[5]))
        mirrors=tuple((1-y,1-x) for x,y in layout)
        labelled=set(permutations(layout))|set(permutations(mirrors))
        assert len(labelled)==12 and all(energy(t,Q(1,4))==costs[0] for t in labelled)
    print('All exact checks passed.')
if __name__=='__main__':main()
