"""Independent checks of examples and finite samples. Run without -O."""
from collections import deque
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd

def savings(n, edges):
    adj = [[] for _ in range(n)]
    for a,b in list(edges)+[(i,i+1) for i in range(n-1)]:
        adj[a].append(b)
        adj[b].append(a)
    benefit = 0
    for i in range(n):
        q = deque([i])
        d = {i:0}
        while q:
            u = q.popleft()
            for v in adj[u]:
                if v not in d:
                    d[v]=d[u]+1
                    q.append(v)
        benefit += sum(j-i-d[j] for j in range(i+1,n))
    return benefit

def score(n, edges):
    assert len(set(edges))==3 and all(0<=a<b-1<n-1 for a,b in edges)
    return tuple(sum(savings(n,s) for s in combinations(edges,k)) for k in range(1,4))

def value(v, p):
    s,t,u=v
    return (1-p)**2*s+p*(1-p)*t+p*p*u

# The last row of the 34-vertex example has asymmetric tails.
def compare(n,edges,expected):
    v=score(n,edges)
    assert v==expected
    print(n,edges,v)
    return v

if __name__ == "__main__":
    for n,head,pivot,end,table in [
        (26,3,15,22,[(2861,4125,1632),(2810,4159,1629)]),
        (34,4,20,29,[(6592,9530,3797),(6504,9589,3793)])]:
        for i,expected in enumerate(table):
            compare(n,[(head,pivot),(head,end),(3*head+i,end)],expected)
    compare(34,[(3,20),(3,29),(12,29)],(6478,9476,3802))
    core = {
        "A": ([(2,10),(2,15),(6,15)],[(896,1287,505),(167,226,87),(164,227,87),(27,32,12)]),
        "B": ([(2,10),(2,15),(7,15)],[(872,1303,503),(161,229,87),(161,229,87),(26,32,12)]),
        "D": ([(1,10),(1,15),(5,15)],[(889,1266,498),(194,258,99),(160,224,86),(30,35,13)]),
        "E": ([(2,11),(2,16),(6,16)],[(893,1265,498),(164,223,86),(190,259,99),(30,35,13)])}
    for L,R in product(range(7),repeat=2):
        data={}
        for k,(es,coeffs) in core.items():
            data[k]=score(18+L+R,[(a+L,b+L) for a,b in es])
            assert data[k]==tuple(v+L*l+R*r+L*R*t for v,l,r,t in zip(*coeffs))
        if L+R:
            C=data["E" if L<=R else "D"]
            for key in ["A","B"]:
                assert all(x-y>=z for x,y,z in zip(C,data[key],(19,-11,5)))
        c,b=24+6*L+3*R+L*R,16+3*L+2*R
        for x,sign in [(1,1),(Q(b,4),-1),(b,1)]:
            p=Q(x)/(1+x)
            assert sign*(value(data['A'],p)-value(data['B'],p))>0
    print("49 pairs of tail lengths, four layouts each, passed.")
    for n in range(2,13):
        g=sorted(((a,b) for a,b in product(range(1,n+1),repeat=2) if gcd(a,b)==1),
                 key=lambda v:Q(v[0],sum(v)))
        assert 4*len(g)>=n*n
        u=9*n*n
        catalog=[(6*u,9*u,8*u)]
        for (a,b),(c,d) in zip(g,g[1:]):
            e,f,h,i=2*a+c,2*b+d,a+2*c,b+2*d
            catalog.append((3*(2*u-e*h),3*(3*u+e*i+f*h),8*u-3*f*i))
        for idx,(a,b) in enumerate(g):
            samples=[(Q(a,a+b),0)]
            if idx:
                c,d=g[idx-1]
                samples.append((Q(a+c,a+b+c+d),idx))
            for p,winner in samples:
                best=value(catalog[winner],p)
                assert all(value(v,p)<best for j,v in enumerate(catalog) if j!=winner)
    print("Abstract integer construction passed for N = 2 through 12.")
