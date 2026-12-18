"""Subset moments on actual Moore graphs and integer arithmetic at k=57."""
from itertools import combinations
from random import Random

def models():
    V=range(5)
    yield 2,V,{(a,b) for a,b in combinations(V,2) if (b-a)%5 in (1,4)}
    V=range(10)
    L=list(combinations(range(5),2))
    yield 3,V,{(a,b) for a,b in combinations(V,2) if not set(L[a])&set(L[b])}
    V=range(50)
    def adj(a,b):
        i,j=divmod(a,5)
        k,l=divmod(b,5)
        if k<5:return i==k and (l-j)%5 in (1,4)
        if i>=5:return i==k and (l-j)%5 in (2,3)
        return (i*k+j-l)%5==0
    yield 7,V,{(a,b) for a,b in combinations(V,2) if adj(a,b)}
def neighborhoods(k,V,E):
    N={x:{y for u,y in E if u==x}|{y for y,v in E if v==x} for x in V}
    assert all(len(N[x])==k for x in V)
    assert all(len(N[x]&N[y])+(y in N[x])==1 for x,y in combinations(V,2))
    return N

def subsets(k,V):
    if k<=3:
        for i in range(len(V)+1):
            yield from map(set,combinations(V,i))
    else:
        rng=Random(54057)
        for i in range(len(V)+1):
            for _ in range(10):
                yield set(rng.sample(V,i))

def check_graph(k,V,E):
    N=neighborhoods(k,V,E)
    tested=0
    for S in subsets(k,V):
        s=len(S)
        b=[len(S&N[x]) for x in V]
        A=2*sum(x in S and y in S for x,y in E)
        c=sum((x in S)!=(y in S) for x,y in E)
        assert A+c==k*s and sum(b)==s*k
        assert sum(t*t for t in b)+A+s==s*(s+k)
        assert all(b[x]+sum(b[y] for y in N[x])==s+(k-1)*(x in S) for x in V)
        for a,u,v in [(8,50,s),(-7,65,s),(1,-2,-1)]:
            z=[u*(b[x]+a*(x in S))-v for x in V]
            assert sum(z)==u*s*(k+a)-len(V)*v
            assert sum(t*t for t in z)==u*u*(s*(s+k-1+a*a)+(2*a-1)*A)-2*u*v*s*(k+a)+len(V)*v*v
        tested+=1
    print(f'k={k} tested {tested} subsets, repeated samples allowed at k=7')

def degree57():
    # This tests equivalent formulas on integer parameters, not graph existence.
    n=3250
    for s in range(n+1):
        D=s*(n-s)
        q,r=divmod(s,50)
        p,t=divmod(s,65)
        lower=(3*D+10*t*(65-t)+194)//195
        upper=(3*D-13*r*(50-r))//150
        assert (D+64)//65<=lower<=upper<=D//50
        for c in (lower-1, lower, upper, upper+1):
            A=57*s-c
            for a,u,shift,rem,rhs in [(8,50,q,r,750*(D-50*c)),(-7,65,p,t,975*(65*c-D))]:
                total=s*(57+a)
                second=s*(s+56+a*a)+(2*a-1)*A
                assert rhs==u*u*second-2*u*s*total+n*s*s
                assert rhs-n*rem*(u-rem)==u*u*(second-(2*shift+1)*total+n*shift*(shift+1))
                assert (rhs>=n*rem*(u-rem)) == (c<=upper if u==50 else c>=lower)
        if s in (399,400,401,450,1625):
            print(f's={s} basic={(D+64)//65}..{D//50} rounded={lower}..{upper}')
    print('k=57 checked all 3251 sizes at both rounded endpoints and their exterior neighbors')

if __name__=='__main__':
    for graph in models():
        check_graph(*graph)
    degree57()
