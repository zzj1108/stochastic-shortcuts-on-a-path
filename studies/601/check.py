"""Exact integer arithmetic for the auxiliary histogram relaxation. Python 3.11+."""
from itertools import combinations_with_replacement,product
from functools import lru_cache
from pathlib import Path
import csv,io,sys

def verify_affine():
    V=list(product(range(5),repeat=2))
    count=0
    D={}
    for x in V:
        for b in V[1:]:
            row=[tuple((a+t*d)%5 for a,d in zip(x,b)) for t in range(5)]
            assert len(set(row))==5
            for i in range(5):
                for j in range(i):
                    key=(i,j,row[i],row[j])
                    assert key not in D
                    D[key]=count
            count+=1
            for k in (0,1):assert len(set(y[k] for y in row))==(1 if b[k]==0 else 5)
    assert count==600 and len(D)==6000
    assert len({(x[0],x[1]) for x in V})==25

@lru_cache(None)
def witness(m,d):
    """Return a minimum positive-row histogram with the given two moments."""
    if not 0<=d<=m*(m-1):return None
    u=m*(11-m)
    best=None
    for k in range(20*d//12+1):
        for j in range((10*d-6*k)//3+1):
            l=10*d-3*j-6*k
            h=5*u-15*d+3*j+8*k
            if h<0:continue
            r=(h+l+j+k,h,l,j,k)
            if best is None or r<best:best=r
    if best:
        t,h,l,j,k=best
        assert min(best)>=0 and h+2*l+3*j+4*k==5*(u+d) and 2*l+6*j+12*k==20*d
        assert 5*u<=t+5*d and 10*u<=3*t
    return best

@lru_cache(None)
def candidates(m,t):
    return tuple(d for d in range(m*(m-1)+1) if (r:=witness(m,d)) and r[0]<=t)

def feasibility(v,t):
    base=sum(x*(11-x) for x in v)
    cur={0:()}
    for m in v:
        cur={a+b:q+(b,) for a,q in cur.items() for b in reversed(candidates(m,t)) if a+b<=t-base}
        if not cur:return None
    return cur.get(t-base)

def binary(v,t):
    x=1
    for m in reversed(v):
        y=0
        for d in candidates(m,t):y|=x<<d
        x=y
    return bool((x>>(t-sum(m*(11-m) for m in v)))&1)

def ranges(seq):
    out=[]
    for n in seq:
        if out and n==out[-1][1]+1:out[-1][1]=n
        else:out.append([n,n])
    return ', '.join(str(i) if i==j else f'{i}–{j}' for i,j in out) or '∅'
def items():
    for v in combinations_with_replacement(range(12),5):
        if sum(v)!=11:continue
        n=sum(x>0 for x in v)
        b=sum(x*(11-x) for x in v)
        q=[]
        for t in range(b,111):
            k=feasibility(v,t)
            assert binary(v,t)==(k is not None)
            if k is not None:q.append(t)
        assert q
        t=min(q);ds=feasibility(v,t)
        m=max(v)
        floor=max(0,(5*m*(11-m)-b+5)//6,(10*m*(11-m)-3*b+2)//3)
        assert t-b>=floor and (n==1 or n*(t-b)>=20)
        assert n==1 or n*floor>=20
        yield (v,n,b,floor,t-b,q,ds)
def tables():
    tabs=[]
    for head,rows in [
        (['parts','support','spread','analytic','minimum','admissible_mixed','one_vector'],
         [(' '.join(map(str,v)),n,b,a,d,ranges(q),' '.join(map(str,e))) for v,n,b,a,d,q,e in items()]),
        (['m','exception','min_rows','n1','n2','n3','n4'],
         [(m,d,*witness(m,d)) for m in range(12) for d in range(m*(m-1)+1)
           if witness(m,d) and witness(m,d)[0]<=110])]:
        f=io.StringIO()
        w=csv.writer(f,lineterminator='\n');w.writerow(head);w.writerows(rows);tabs.append(f.getvalue())
    return tabs
if __name__=='__main__':
    verify_affine()
    result=list(items())
    assert len(result)==37
    assert [min(r[4] for r in result if r[1]==n) for n in range(1,6)]==[0,30,20,12,4]
    for path,data in zip(['profiles.csv','histograms.csv'],tables()):
        if '--write' in sys.argv:Path(path).write_text(data)
        else:assert Path(path).read_text()==data
    print('Verified 37 partitions and independent marginals. Checked 600 affine rows. No graph realization is assumed.')
