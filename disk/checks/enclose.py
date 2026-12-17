"""Rational residual checks for the real branch in Paper XXIX.

mpmath only suggests rational candidate vectors. The residual and interval
endpoints below are bounded using exact arithmetic in Q(sqrt(2)).
Dependencies: SymPy 1.14.0 and mpmath 1.3.0.
"""
from math import isqrt
import mpmath as mp
import sympy as s
from audit import terms, f, V, A, B, r

mp.mp.dps=110
scale=10**85
den=10**210
lo=s.Rational(isqrt(2*den**2),den)
hi=lo+1/s.Integer(den)
assert lo**2 < 2 < hi**2 and lo>0
rows=terms(f)
def interval(expr):
    expr=s.expand(expr)
    b=expr.coeff(r)
    a=s.expand(expr-b*r)
    assert a.is_Rational and b.is_Rational
    return (a+min(b*lo,b*hi),a+max(b*lo,b*hi))

def certify(denominator):
    p=s.Rational(1,denominator)
    t=mp.mpf(1)/denominator
    # Numerical search. The proof below only needs the candidate obtained.
    coeff=[[(v,mp.mpf(str(s.N(c,110)))*t**k) for (k,*v),c in row] for row in rows]
    cand=[mp.mpf(0)]*4
    for _ in range(350):
        cand=[mp.fsum(c*mp.fprod(x**j for x,j in zip(cand,v)) for v,c in row) for row in coeff]
    w=[s.Rational(int(mp.nint(x*scale)),scale) for x in cand]
    assert all(abs(x)<=m for x,m in zip(w,[1,2,1,4]))
    # From here all comparisons are exact.
    eps=s.S.Zero
    for wi,row in zip(w,rows):
        P=sum(c*p**k*s.prod(x**j for x,j in zip(w,v)) for (k,*v),c in row)
        l,h=interval(P-wi)
        eps=max(eps,abs(l),abs(h))
    err=eps/(1-s.Rational(31,4)*p)
    assert err < s.Rational(1,10**80)
    pos=[c+p**2*x for c,x in zip([A,B-V*p,B,B+V*p],w)]
    print(f"p = 1/{denominator}, normalized error < 10^(-80)")
    for name,x,m in zip(("a","x","y","z","gap"),pos+[pos[3]-pos[2]],[1,1,1,1,2]):
        l,h=interval(x)
        l-=m*p**2*err
        h+=m*p**2*err
        # The entire enclosure rounds to the same decimal.
        unit=10**18
        j=s.floor(l*unit+s.Rational(1,2))
        assert j==s.floor(h*unit+s.Rational(1,2))
        assert 0<j<unit
        print(" ",name,"0."+str(j).zfill(18))
    return w
if __name__=="__main__":
    for denominator in [20000000,1000,64,16,10,8]:
        certify(denominator)
