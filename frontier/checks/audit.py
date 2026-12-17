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
free = energy([-1,0,1])
bound = energy([-(1+t)/2,-(1-t)/2,1])
for name,poly,expect in [('unconstrained gain',base-free,4*C),
                          ('cap penalty',bound-free,C*(1-t)**2)]:
    assert all(S.simplify(poly.nth(k)) == 0 for k in range(3))
    assert S.simplify(poly.nth(3)-expect)==0
    print(name,'coefficient at p^3 =', S.factor(expect))
print('V =',S.N(V,15))
print('Three-site coefficient =',S.N(C,15))
print('t = cap/(V p), price coefficient, fraction of unconstrained gain')
for i in range(5):
    w=S.Rational(i,4)
    print(w, S.N(C*(1-w)**2,12), (1-w)**2/4)
print('Both cubic coefficients agree. The lower bound is proved separately in Lean.')
