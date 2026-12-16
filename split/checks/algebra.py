"""Exact identities for the pair costs, the four rates and the quarter-probability cubic."""
import sympy as h
a,b,c,d,s,p,e,u,v=h.symbols("a b c d s p e u v")
def part(a,b):return -(b-a)*(1-b+a)/2-(b-a)**3/12+(b-a)*(a+b-1)**2/2
def tent(l,x,y):return l**2/4+l*(x+y)/2-(x-y)**2/4
def rect(l,w,A,B,C,F):
 t=l+(C-A+F-B)/2
 y=h.expand(A-B-C+F)
 assert y in (0,2*s,-2*s)
 return l*w*w/4+w*(tent(l,A,C)+tent(l,B,F))/2-(t*(A-B)**2/2+(2*l-t)*(C-F)**2/2-(0 if y==0 else 2*s)**3/12)/4
def calc(cross):
 z=h.S.Zero
 l,r=(a,a+s) if cross else (a-s,a)
 L=[l,s,c-r,d-c,1-d]
 J=[0,0,1,int(not cross),int(cross),int(cross)]
 tail=[l,z,z,z,z,1-d]
 def D(i,j):return (s if J[i]!=J[j] else z)+tail[i]+tail[j] if i!=j else z
 ans=sum(x**3/3-(x-D(i,i+1))**3/12 for i,x in enumerate(L))
 ans+=2*sum(rect(L[i],L[j],D(i,j),D(i,j+1),D(i+1,j),D(i+1,j+1)) for i in range(5) for j in range(i+1,5))
 return h.expand((h.expand(ans)-h.Rational(1,3)-part(a,c)-part(c,d))/s)
def coeff(cross):
 z=1 if cross else -1
 Q=calc(cross)
 S=h.expand((part(a+z*s,e)-part(a,e))/s)
 T=h.expand(Q+(part(a+z*s,b)-part(a,b))/s)
 U=h.expand((part(a,a+s)+part(a+s,b)-part(a,b))/s if cross else part(a-s,a)/s)
 return S,T,U
Q=h.Rational
C0=list(map(lambda i:Q(i,10**6),[174771,281289,681191,832689]))
Z=[a,b,c,d,e,s]
def C(x):return C0 if not x else [1-i for i in C0[::-1]]
def cert(F,center,rads,V):
 w=h.Poly(F.subs(dict(zip(V,[i+x for i,x in zip(center,V)]))),*V)
 return sum(([1,-1][sum(q)!=0])*abs(t)*h.prod(r**k for k,r in zip(q,rads))*(h.sign(t) if sum(q)==0 else 1) for q,t in w.terms())
S0=part(a,c)+part(a,d)+part(b,d)
T0=2*part(a,c)+2*part(c,d)+(b-a)*calc(1).subs(s,b-a)+part(a,b)+part(b,d)
U0=part(a,b)+part(b,c)+part(c,d)
F0=h.expand((9*S0+3*T0+U0)/16)
