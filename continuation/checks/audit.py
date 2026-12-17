"""Independent rational checks. Only trial generation uses decimal arithmetic."""
from fractions import Fraction as Q
from decimal import Decimal as D, getcontext

getcontext().prec = 95
lo, hi = Q(222276269517,10**12), Q(222276269518,10**12)
mid = (lo + hi) / 2

def step(p, w):
    a, x, y, z = w
    q = 1-p
    def f(t):
        return t-3*t*t/4
    def g(s):
        return 2*s*(1-s)
    da = g(a)-f(x-a)+q*(g(a)-f(y-a))+q*q*(g(a)-f(z-a))
    dx = f(x-a)-q*q*g(x)-p*f(y-x)-p*q*f(z-x)
    dy = q*(f(y-a)-g(y))+p*(f(y-x)-f(z-y))
    dz = q*q*f(z-a)+p*q*f(z-x)+p*f(z-y)-g(z)
    return a-da/5, x-4*dx/7, y-2*dy/5, z-2*dz/5

def block(w):
    return all(Q(l,1000)<=s<=Q(h,1000) for s,l,h in zip(w,(180,640,760,790),(225,820,820,930)))

def residual(p,v):
    return tuple(k*(x-y) for x,y,k in zip(step(p,v),v,(2,1,1,1)))

def generate(p,n):
    v = tuple(D(i)/100 for i in (20,72,79,86))
    r = D(p.numerator)/p.denominator
    for _ in range(820):
        v = step(r,v)
    v = tuple(Q(round(Q(x)*10**n),10**n) for x in v)
    assert block(v)
    return v

def rounded(x,n):
    y = round(x*10**n)
    return str(y//10**n)+'.'+str(y%10**n).zfill(n)

def certified(x,e,n):
    assert rounded(x-e,n)==rounded(x+e,n)
    return rounded(x,n)

for p in [Q(1,20000000),Q(1,8),Q(1,5),Q(9,40),Q(1,4)]:
    v = generate(p,65)
    e = 4*max(map(abs,residual(p,v)))
    assert e<Q(1,10**62)
    print('p =',p,'weighted distance < 1e-62')
    print(*(certified(x,e,16) for x in v),certified(v[3]-v[2],2*e,16))

v = generate(mid,15)
print('trial numerators over 10^15:',*(int(t*10**15) for t in v))
# Degree-two Bernstein coefficients of the weighted residual on [lo,hi].
e = Q(0)
for a,b,c in zip(residual(lo,v),residual(mid,v),residual(hi,v)):
    e = max(e,abs(a),abs(2*b-(a+c)/2),abs(c))
print('whole switch window, 4 times the residual bound:',4*e)
assert 4*e<Q(1,10**12)
print('switch coordinates and last gap, certified to 10 decimals')
print(*(certified(x,Q(1,10**12),10) for x in v),
      certified(v[3]-v[2],Q(2,10**12),10))

for n in [10,20,40,80,100]:
    print('n =',n,'bound',rounded(Q(1,10)*Q(3,4)**n,18))
