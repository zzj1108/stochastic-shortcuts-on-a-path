"""Audit the finite certificate and the sharpness family with integer arithmetic."""
from pathlib import Path
from fractions import Fraction as F
from math import comb
import re
here=Path(__file__).resolve().parent
raw=(here/'frontier.txt').read_text().splitlines()
assert raw[0]=='N 26 4455100 58'
rows=[tuple(map(int,line.split())) for line in raw[1:]]
front={r[:3]:r[3:] for r in rows}
def profiles(s):
    return [tuple(map(int,t.split(','))) for t in re.findall(r'⟨([0-9,]+)⟩',s)]
sets=(here.parent/'Set26.lean').read_text().splitlines()
L,H=map(profiles,sets[2:4])
assert len(front)==len(L)==58 and set(front)==set(L)
assert len(H)==len(set(H))==13 and set(H)<=set(L)
print('layout_count',comb(comb(25,2),3))
print('frontier_size',len(L),'retained',len(H))
def Z(w,m,k):return k*k*w[0]+k*m*w[1]+m*m*w[2]
def winner(p):
    m=p.numerator;k=p.denominator-m
    val={w:Z(w,m,k) for w in L}
    top=max(val.values())
    return [H.index(w) for w in L if val[w]==top]
for p,i in [(F(3,5),8),(F(3,4),9),(F(12,13),8),(F(19,20),10)]:
    assert winner(p)==[i]
    print(p,'winner',i)
cert=(here.parent/'Hull26.lean').read_text().split('def C26')[1].split('theorem realized')[0]
cuts=[]
for line in cert.splitlines():
    if '⟨' not in line:continue
    u,v=profiles(line)
    m,k=map(int,re.search(r'⟩, (\d+), (\d+)\)',line).groups())
    assert m>0 and k>0 and u in H and v in H
    cuts.append((u,v,m,k))
assert len(cuts)==45
print('S T U left right m k')
for w,(u,v,m,k) in zip([a for a in front if a not in H],cuts,strict=True):
    assert w[0]<=u[0] and 2*k*w[0]+m*w[1]<=2*k*u[0]+m*u[1] and Z(w,m,k)<Z(u,m,k)
    assert w[2]<=v[2] and k*w[1]+2*m*w[2]<=k*v[1]+2*m*v[2] and Z(w,m,k)<Z(v,m,k)
    print(*w,H.index(u),H.index(v),m,k)
ordr=list(range(9))+[10,11,12]
lows=list(map(F,'1/10 1/5 3/10 9/20 1/2 3/5 9/10 6/5 12 20 30'.split()))
ups=lows[1:8]+[F(3,2)]+lows[9:]+[F(40)]
print('i j a b c lower upper')
for i,j,lo,hi in zip(ordr[:-1],ordr[1:],lows,ups,strict=True):
    a=H[j][2]-H[i][2]; b=H[j][1]-H[i][1]; c=H[i][0]-H[j][0]
    assert a>0 and c>0 and a*lo**2+b*lo-c<0<a*hi**2+b*hi-c
    print(i,j,a,b,c,lo,hi)
assert [(i,j) for i,a in enumerate(H) for j,b in enumerate(H) if a[0]>b[0] and a[2]>b[2]]==[(8,9)]
assert tuple(a-b for a,b in zip(H[8],H[9]))==(51,-34,3)
for n in range(31):
    k=3*n+2; R=(n+1)*(3*n+4); h=R+1; M=3*R; I=k*(k+2)
    a=(3*k*(n+1),3*k*(n+1),h);b=(0,3*R-1,R)
    def gap(i,d):return Z(a,i,d-i)-Z(b,i,d-i)
    assert M==3*h-3 and all(gap(i,M)>=0 for i in range(M+1))
    assert gap(2*I+1,2*M)<0 and gap(I+1,M+1)<0
print('missed interval and finer detection checked for n = 0 through 30')
