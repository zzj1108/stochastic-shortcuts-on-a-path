"""Independent integer checks for the endpoint theorem. Run Python 3.9+ without -O."""
from collections import deque
from fractions import Fraction
from itertools import combinations
from math import isqrt, comb
from pathlib import Path
import csv
import sys

if not __debug__:
    raise SystemExit('Run without -O to enable assertions')

def reps(M):
    for w in range(isqrt(4*M)+1):
        z=isqrt(M+2*w*w)
        if z*z==M+2*w*w and 3*w<2*z:
            yield z,w

def arithmetic(M):
    result=1
    p=3
    while p*p<=M:
        e=0
        while M%p==0:
            e+=1
            M//=p
        if p%8 in (3,5):
            if e%2: return 0
        else:
            result*=e+1
        p+=2
    if M>1: result*=2 if M%8 in (1,7) else 0
    return result

def rows(h):
    for code in 'ABCD':
        M=8*h+(1 if code in 'AC' else -1)
        for z,w in reps(M):
            if code in 'AD': z,w=z+2*w,z+w
            yield code,z,w

def cell(code,z,w):
    a=(w-{'A':1,'B':3,'C':2,'D':2}[code])//2
    m=(z+(3 if code=='D' else 1))//2
    k=2*m+int(code in 'AB')
    return 2*a+k+1,a,a+k

def gain(n,a,b):
    k=b-a
    m=k//2
    v=m*(m+1)*(m+2)//3 if k%2 else m*(m+1)*(2*m+1)//6
    r=n-1-b
    return (k-1)*a*r+(a+r)*(k*k//4)+v

def bfs_gain(n,edges):
    adj=[[] for _ in range(n)]
    for a,b in [(i,i+1) for i in range(n-1)]+list(edges):
        adj[a].append(b)
        adj[b].append(a)
    total=0
    for src in range(n):
        dist=[-1]*n
        dist[src]=0
        queue=deque([src])
        while queue:
            i=queue.popleft()
            for j in adj[i]:
                if dist[j]<0:
                    dist[j]=dist[i]+1
                    queue.append(j)
        total+=sum(dist[src+1:])
    return (n**3-n)//6-total

def props(a,b):
    k=b-a
    m=k//2
    X=(a+1)**2
    Y=(a+1)*((k-1)//2)
    Z=comb(m,2)
    return X,Y,Z

def check_small():
    count=0
    for n in range(5,45):
        for a in range((n-5)//2+1):
            b=n-1-a
            O,I,U,V=(a,b),(a+1,b-1),(a,b-1),(a+1,b)
            J=lambda p,q:bfs_gain(n,(p,q))
            ou,iu,oi,uv=J(O,U),J(I,U),J(O,I),J(U,V)
            X,Y,Z=props(a,b)
            m=(b-a)//2
            t=(b-a-1)//2
            assert uv-ou==iu-oi==Y-X and uv-iu==ou-oi==Y-Z
            assert ou-gain(n,*O)==Y+comb(t,2)
            assert iu-gain(n,*I)==X+Y
            assert gain(n,*U)==gain(n,*V)==bfs_gain(n,[U])
            go,gi=(gain(n,*e)-gain(n,*U) for e in (O,I))
            if n%2==0:
                assert 8*go==2*(2*a+1)**2-(2*m-1)**2-1
                assert 8*gi==(2*m-1)**2-2*(2*a+3)**2+1
            else:
                assert 8*gi==(2*m-1)**2-2*(2*a+2)**2-1
                assert 8*go==1-(2*m-3)**2+2*(2*a+2)**2
            count+=1
    print('BFS verified cells',count)

def side(n,H,h):
    # Sign of n^2/(H+h) - (28+20*sqrt(2)).
    r=n*n-28*(H+h)
    return 'above' if r>0 and r*r>800*(H+h)**2 else 'below'

def certify(code,z,w,h=1):
    n,a,b=cell(code,z,w)
    O,I,U,V=(a,b),(a+1,b-1),(a,b-1),(a+1,b)
    special={O,I,U,V}
    old,new={'A':('OU','UV'),'B':('IU','UV'),'C':('OI','OU'),'D':('OI','IU')}[code]
    lookup=dict(O=O,I=I,U=U,V=V)
    def prof(pair):
        e,f=map(lookup.get,pair)
        return gain(n,*e)+gain(n,*f),bfs_gain(n,(e,f))
    specialprof={p:prof(p) for p in ('OU','IU','OI','UV')}
    specialprof.update(OV=specialprof['OU'],IV=specialprof['IU'])
    S,T=specialprof[old]
    L=S-specialprof[new][0]
    J=specialprof[new][1]-T
    X,Y,Z=props(a,b)
    assert J==Y-(X if code in 'AD' else Z) and h==L and J>0
    assert max(specialprof.values())==(S,T)
    assert max(J*s+h*t for s,t in specialprof.values())==J*S+h*T
    # Replacement by O gives joint <= g(O)+binom(n,2)*(D(e)+D(f)).
    # Screen all pairs with at least one edge outside the four.
    Q=comb(n,2)
    top=top_out=g_top=g_out=-1
    for i in range(n-2):
        for j in range(i+2,n):
            g=gain(n,i,j)
            val=J*g+h*Q*(abs(i-a)+abs(j-b))
            if val>top:top=val
            if g>g_top:g_top=g
            if (i,j) not in special:
                if val>top_out:top_out=val
                if g>g_out:g_out=g
    margin=J*S+h*T-(top+top_out+h*gain(n,*O))
    assert g_top+g_out<S and margin>0,(code,n,g_top+g_out-S,margin)
    name=side(n,J,h)
    assert name==('below' if code=='D' else 'above')
    return [code,n,z,w,a,b,old,new,h,J,str(Fraction(h,J+h)),str(Fraction(n*n*h,J+h)),name,margin]

def main():
    check_small()
    level=0
    for h in range(1,1001):
        for M in (8*h-1,8*h+1):
            assert len(list(reps(M)))==arithmetic(M)
        if level==0 and not list(rows(h)):level=h
    assert level==7
    print('Norm counts verified for 2000 targets. First missing level',level)
    for h in range(1,101):
        for code,z,w in rows(h):
            for j in range(16):
                n,a,b=cell(code,z,w)
                if n>=1000*h:
                    X,Y,Z=props(a,b)
                    H=Y-(X if code in 'AD' else Z)
                    assert n==z+w+(2 if code in 'AD' else 0)
                    assert side(n,H,h)==('below' if code=='D' else 'above')
                z,w=3*z+4*w,2*z+3*w
    print('Checked large-orbit signs for levels 1 through 100 (not a proof of optimality).')
    writer=csv.writer(sys.stdout,lineterminator='\n')
    writer.writerow('case n z w a b old new h H p n2p side margin'.split())
    for code,z,w in rows(1):
        while cell(code,z,w)[0]<485:z,w=3*z+4*w,2*z+3*w
        writer.writerow(certify(code,z,w))
if __name__=='__main__':main()
