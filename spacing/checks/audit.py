"""Check both attaining families from the eight exact distance integrals.
Requires SymPy. This computation does not call Lean or fit numerical data.
"""
from itertools import product
import sympy as S

p, t = S.symbols('p t', real=True)
tau = 2-S.sqrt(2)
a = (1-tau)/2
b = (1+tau)/2
V = (11*S.sqrt(2)-12)/7
C = (148-103*S.sqrt(2))/28
L = lambda x:x**2-2*x**3/3
G = lambda x:x**2/2-x**3/4

def state(leaves):
    # In increasing order, with zero inner gaps allowed.
    if not leaves:
        return S.Rational(1,3)
    sites = [a]+leaves
    return L(a)+L(1-sites[-1])+sum(G(y-x) for x,y in zip(sites,sites[1:]))

def energy(offsets):
    ans = 0
    for mask in product((0,1),repeat=3):
        k = sum(mask)
        ans += p**k*(1-p)**(3-k)*state([b+p*V*x for x,on in zip(offsets,mask) if on])
    return S.Poly(S.expand(ans),p)

base = energy([0,0,0])
low = energy([-(1+t)/2,-(1-t)/2,1])-base
high = energy([-1,(1-t)/2,(1+t)/2])-base
free = energy([-1,0,1])-base
G3 = C*(1-t)**2
H4 = V**2*(1-t)*(tau+(23-5*tau)*(1+t)/28)
D4 = V**2*(1-t)*((2+23*tau)/14+(18-3*tau)*t/28)
for poly,e3,e4 in [(high-free,G3,-H4),(low-high,0,D4),(free,-4*C,3*V**2)]:
    assert all(S.simplify(poly.nth(k))==0 for k in range(3))
    assert S.simplify(poly.nth(3)-e3)==0
    assert S.simplify(poly.nth(4)-e4)==0
print('t, cubic penalty, quartic correction, gap between trials at order four')
for i in range(5):
    u=S.Rational(i,4)
    print(u,*[S.N(c.subs(t,u),12) for c in [G3,-H4,D4]])
print('lambda =',S.N((9852-9276*S.sqrt(2))/2058,14))
print('Eight-state trial coefficients agree. Global bounds are proved separately in Lean.')
