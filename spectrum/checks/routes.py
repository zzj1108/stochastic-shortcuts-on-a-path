"""Independent metric check for the seven branches. Does not search all competitors.
Floyd-Warshall on shortcut endpoints, followed by exact interval sums.
Compare to uncompressed BFS for every layout on the five- to nine-vertex paths.
"""
from math import sqrt
from itertools import combinations
from envelope import rows, G, sub, check
from example import bfs_gain, gain

def total_gain(n,edges):
    V=sorted({i for edge in edges for i in edge})
    R=range(len(V))
    D=[[abs(x-y) for y in V] for x in V]
    for x,y in edges:
        i,j=V.index(x),V.index(y)
        D[i][j]=D[j][i]=1
    for k in R:
        for i in R:
            for j in R:
                D[i][j]=min(D[i][j],D[i][k]+D[k][j])
    total=0
    for x in range(n):
        # The direct path (x,0) and all last endpoint options (z,w).
        q=[(x,0)]+[(z,min(abs(x-y)+D[i][j] for i,y in enumerate(V))) for j,z in enumerate(V)]
        L=x+1
        for end in V+[n]:
            if end<L:continue
            # y in [L,end), distance is min(y+a,b-y)
            a=min(w-z for z,w in q if z<=L)
            b=min((w+z for z,w in q if z>=end),default=4*n)
            m=min(end,max(L,(b-a)//2+1))
            total+=(m-L)*(2*a+m-1+L)//2+(end-m)*(2*b-m-end+1)//2
            L=end
    return (n**3-n)//6-total

def phase(n):
    kappa=2*n-1-sqrt(2*(n-1)**2+1)
    k0=n-1+2*round((kappa-(n-1))/2)
    return abs(kappa-k0),k0,1 if kappa>=k0 else -1

def edge(n,k0,sg,p):
    h,b=p
    k=k0+sg*h
    a=(n-1-k+b)//2
    check(2*a+k-(n-1)==b)
    return a,a+k
def real(x):
    return x[0]+x[1]*sqrt(2)
def main():
    tested=0
    for n in range(5,10):
        edges=[(a,b) for a,b in combinations(range(n),2) if b-a>=2]
        for pair in combinations(edges,2):
            check(bfs_gain(n,pair)==total_gain(n,pair))
            tested+=1
    print('BFS and interval sums agree on',tested,'small layouts.')
    for i,(par,xl,xr,A,B,I,S) in enumerate(rows,1):
        target=(real(xl)+real(xr))/4
        n=min(range(10000+par,12000,2),key=lambda m:abs(phase(m)[0]-target))
        x,k0,sg=phase(n)
        def values(pair):
            e,f=(edge(n,k0,sg,p) for p in pair)
            return gain(n,*e)+gain(n,*f),total_gain(n,(e,f))
        s,t=values(A)
        a,b=values(B)
        l=s-a; j=b-t
        check(l>0 and j>0)
        pred=real(I)+real(S)*x
        est=(3-2*sqrt(2))/4*real(sub(G(B),G(A)))
        print(f'{i}  n={n}  x={x:.7f}  nL/(L+H)={n*l/(l+j):.7f}  F={pred:.7f}  H/n^2={j/n**2:.7f}  expected={est:.7f}')
if __name__=='__main__':main()
