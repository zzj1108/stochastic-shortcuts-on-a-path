"""Exact selection of t for alpha=3/2 and C=1. The last column alone is rounded."""
from decimal import Decimal, localcontext
from fractions import Fraction

def multiplier(w):
    # c^3 = 4*(sqrt(2)-1)^5 = 4*(29*sqrt(2)-41).
    # k <= c*w^(1/3)/2 iff (2*k^3 + 41*w)^2 <= 2*(29*w)^2.
    lo,hi=0,w
    while hi-lo>1:
        mid=(lo+hi)//2
        if (2*mid**3 + 41*w)**2 <= 2*(29*w)**2:
            lo=mid
        else:
            hi=mid
    return 2*lo+3

def main():
    z,w=7,5
    print('i,w,t,n,d,J,threshold,n^(3/2)*threshold')
    for i in range(24):
        t=multiplier(w)
        if w>=2000000*t:
            n=t*(z+w)+2
            d=(t*t-1)//8
            J=((t*w+1)*t*(z-w))//4
            l,m=(t*w-1)//2,(t*z+1)//2
            if not (z*z-2*w*w==-1 and d==l*(l+1)-m*(m-1)//2 and
                    J==(l+1)*(m-l-1)>6000*n*d and n<=16*(min(l,m)-2*d)):
                raise ArithmeticError('certificate failed')
            with localcontext() as ctx:
                ctx.prec=50
                value=Decimal(n).sqrt()*n*d/(d+J)
                print(i,w,t,n,d,J,Fraction(d,d+J),f'{value:.10f}',sep=',')
        z,w=3*z+4*w,2*z+3*w
if __name__=='__main__':main()
