"""Independent symbolic audit. Reconstruct the iteration from the ordered cost.
Requires SymPy 1.14.0. The Lean verification is independent of this program.
"""
import sympy as s
r=s.sqrt(2)
t=2-r
d,m=1+t/2,1-3*t/2
H=s.Matrix([[3*d,-m,-m,-m], [-m,d,0,0],[-m,0,d,0],[-m,0,0,d]])
I=H.inv().applyfunc(s.radsimp)
P,a,x,y,z=s.symbols('p a x y z')
A,B=(1-t)/2,(1+t)/2
V=(11*r-12)/7
L=a*P**2+A
X=x*P**2+B-V*P
Y=y*P**2+B
Z=z*P**2+B+V*P
G=lambda j:j**2/2-j**3/4
T=lambda j:j**2-2*j**3/3
F=lambda i,j:T(i)+G(j-i)+T(1-j)-s.Rational(1,3)
q=1-P
J=F(L,X)+q*F(L,Y)+q*q*F(L,Z)+P*(F(X,Y)+q*F(X,Z)+F(Y,Z))
U=s.Matrix([a,x,y,z])
D=s.Matrix([s.expand(J.diff(i)/P**4) for i in U])
f=(U-I*D).applyfunc(s.expand)
g=(D-H*U).applyfunc(s.expand)
def terms(w):
 return [s.Poly(j,P,a,x,y,z).terms() for j in w]

if __name__=='__main__':
    assert (H*(U-f)-D).applyfunc(s.expand)==s.zeros(4,1)
    radii=[1,2,1,4]
    print("component, p-degree, magnitude (x1000), Lipschitz bound (x1000)")
    for i,row in enumerate(terms(f)):
        M=[0]*5
        L=[0]*5
        for (k,*v),c in row:
            assert k<=4 and sum(v)<=2
            assert k>0 or sum(v)==0
            # Round the exact algebraic magnitude up. One extra unit covers
            # the precision of the sqrt(2) enclosure used in the Lean rows.
            cap=s.ceiling(10**5*abs(c))+1
            assert s.simplify(cap/10**5-abs(c))>0
            b=cap*s.prod(w**e for w,e in zip(radii,v))
            M[k]+=b
            L[k]+=b*sum(s.Rational(e,w) for w,e in zip(radii,v))
        ms=ls=0
        for k in (4,3,2,1):
            mm=s.ceiling(s.Rational(M[k],100))
            ll=s.ceiling(s.Rational(L[k],100))
            print('axyz'[i],k,mm,ll)
            ms=mm/1000+s.Rational(251,2000)*ms
            ls=ll/1000+s.Rational(251,2000)*ls
        assert ms <= [s.Rational(9,2),s.Rational(41,4),s.Rational(13,2),s.Rational(37,2)][i]
        assert ls <= s.Rational(31,4)
        assert M[0]/100000+ms*s.Rational(251,2000) < radii[i]
        print("tail",ms,ls,"image",M[0]/100000+ms*s.Rational(251,2000),"radius",radii[i])
    print("All four image bounds and contraction tests passed.")

