"""Decimal Newton reconstruction for the nine equations. The exact checks live in Lean."""
from decimal import Decimal as D, localcontext

def part(x,y):
    s=y-x
    return -s*(1-s)/2-s**3/12+s*(x+y-1)**2/2

def hub(p,a,b,c,d):
    q=1-p
    return part(a,b)+q*part(a,c)+q*q*part(a,d)+p*(part(b,c)+q*part(b,d)+part(c,d))

def wedge(p,a,b,c,d):
    q,r=1-p,b-a
    toll=(-12*a*c-12*a*d+24*a+3*c*c+6*c*d-3*c*r-12*c-9*d*d+3*d*r+12*d+9*r*r-6*r)/12
    s=part(a,c)+part(a,d)+part(b,d)
    t=2*part(a,c)+2*part(c,d)+r*toll+part(a,b)+part(b,d)
    u=part(a,b)+part(b,c)+part(c,d)
    return q*q*s+p*q*t+p*p*u

def deriv(f,x,i):
    # Exact stencil for degree <= 4 in each coordinate, up to decimal rounding.
    h=D('0.0001')
    def at(k):
        return f(*(x[:i]+(x[i]+k*h,)+x[i+1:]))
    return (at(-2)-8*at(-1)+8*at(1)-at(2))/(12*h)

def system(*x):
    h,w=x[:5],x[:1]+x[5:]
    return tuple(deriv(f,z,i) for f,z in [(hub,h),(wedge,w)] for i in range(1,5))+(hub(*h)-wedge(*w),)

def newton(x):
    f=system(*x)
    rows=[]
    for i,b in enumerate(f):
        rows.append([deriv(lambda *y:system(*y)[i],x,j) for j in range(9)]+[-b])
    for j in range(9):
        k=max(range(j,9),key=lambda i:abs(rows[i][j]))
        rows[k],rows[j]=rows[j],rows[k]
        rows[j]=[e/rows[j][j] for e in rows[j]]
        for i in range(9):
            if i!=j:rows[i]=[e-rows[i][j]*d for e,d in zip(rows[i],rows[j])]
    return tuple(t+r[-1] for t,r in zip(x,rows))

if __name__=='__main__':
    with localcontext() as ctx:
        ctx.prec=80
        x=tuple(D(i)/10**6 for i in (163550,203613,712959,789916,847491,186377,251514,715192,822933))
        for step in range(5):x=newton(x)
        for name,y in zip(('p','H.a','H.b','H.c','H.d','W.a','W.b','W.c','W.d'),x):
            print(name,format(y,'.42f'))
        h,w=x[:5],x[:1]+x[5:]
        print('energy',format(D(1)/3+x[0]*hub(*h),'.32f'))
        print('jump',format(x[0]*(deriv(hub,h,0)-deriv(wedge,w,0)),'.32f'))
        print('max residual below 1e-60',max(map(abs,system(*x)))<D('1e-60'))
