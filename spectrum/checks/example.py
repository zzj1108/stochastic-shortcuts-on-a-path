"""A finite certificate for n=2858. Python integers only. Run without third-party packages."""
from collections import deque
from fractions import Fraction
from math import comb

def require(x):
    if not x: raise ArithmeticError('certificate rejected')

def gain(n,a,b):
    k=b-a
    m=k//2
    v=m*(m+1)*(m+2)//3 if k%2 else m*(m+1)*(2*m+1)//6
    r=n-1-b
    return (k-1)*a*r+(a+r)*(k*k//4)+v

def bfs_gain(n,edges):
    adj=[[] for _ in range(n)]
    for a,b in [(i,i+1) for i in range(n-1)]+list(edges):
        adj[a].append(b); adj[b].append(a)
    total=0
    for src in range(n):
        dist=[-1]*n; dist[src]=0; queue=deque([src])
        while queue:
            i=queue.popleft()
            for j in adj[i]:
                if dist[j]<0:
                    dist[j]=dist[i]+1
                    queue.append(j)
        total+=sum(dist[src+1:])
    return (n**3-n)//6-total

def main():
    z,w,t=239,169,7
    l,m=(t*w-1)//2,(t*z+1)//2
    n=2*(l+m+1); a,b=l,l+2*m+1
    q,u,v=(a,b),(a,b-1),(a+1,b)
    M=gain(n,*q)
    d=M-gain(n,*u)
    require(0<d==M-gain(n,*v)==(t*t-1)//8)
    T0=bfs_gain(n,(q,u)); T1=bfs_gain(n,(u,v)); J=T1-T0
    require(0<J==(l+1)*(m-l-1))
    # For every outside edge e with loss x and displacement D from q,
    # J*(x-d)>d*binom(n,2)*(D+1). One outside and one special edge
    # are covered directly. With two outside edges, add their inequalities.
    minimum=None; seen=0; args=[]
    for i in range(n-2):
        for j in range(i+2,n):
            if (i,j) in (q,u,v):continue
            x=M-gain(n,i,j); D=abs(i-a)+abs(j-b)
            margin=J*(x-d)-d*comb(n,2)*(D+1)
            if minimum is None or margin<minimum:
                minimum=margin; args=[(i,j)]
            elif margin==minimum:args.append((i,j))
            seen+=1
    require(seen==comb(n-1,2)-3 and minimum>0)
    print('n =',n, 'q, u, v =', q,u,v)
    print('T0, T1 =',T0,T1,'d, J =',d,J)
    print('outside edges =',seen,'minimum margin =',minimum,'at',args)
    print('exact first transition =',Fraction(d,d+J))
if __name__=='__main__':main()
