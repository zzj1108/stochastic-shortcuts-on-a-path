"""Audit rational certificates and path integrals. Python 3.10+ with SymPy."""
from itertools import combinations
from pathlib import Path
import sympy as s
from integration import cost, energy, Q

X = s.symbols("a x y z")
pairs = list(combinations(range(4), 2))
# Polar parameters are in hundredths. Cuts and trial centers are in 1/100000.
data = [
    ('Low', 38, 38, 30295, (19057, 60922, 77010, 87697), (10915, 34553, 74227, 86217)),
    ('Mid', 38, 70, 27500, (17357, 52878, 74086, 88542), (11168, 35421, 71472, 87331)),
    ('High', 70, 70, 25400, (15682, 47234, 70822, 88811), (11389, 36183, 68596, 88005)),
    ('Tail', 70, 100, 23600, (13481, 41327, 66681, 88626), (11559, 36774, 65751, 88298)),
    ('Half', 50, 50, 28075, (17959, 55424, 75081, 88401), (11107, 35213, 72170, 87097)),
]

def part(l, r):
    t = r-l
    return -t*(1-t)/2-t**3/12+t*(l+r-1)**2/2

def recover(name, u, v, cut, m, center):
    p = (u+v)/2
    weights = ([1,0,0,1,1-p,p] if m else
               [1,1-p,(1-u)*(1-v),p,p-u*v,p])
    F = sum(w*part(X[i],X[j]) for w,(i,j) in zip(weights,pairs))
    terms = []
    for n in range(4):
        k = sum(w*((n==i)-(n==j)) for w,(i,j) in zip(weights,pairs))
        if k:
            terms.append((s.Rational(2,3)*abs(k), X[n] if k>0 else 1-X[n]))
    for w,(i,j) in zip(weights,pairs):
        if w:
            terms.append((w*s.Rational(1,4), X[j]-X[i]))
    sub = dict(zip(X,[s.Rational(t,100000) for t in center]))
    squares = [(w,1-t,t-t.subs(sub)) for w,t in terms]
    P = s.expand(F-sum(w*l*z**2 for w,l,z in squares))
    assert s.Poly(P,*X).total_degree()==2
    for t in X:
        g,d = P.coeff(t,2), P.coeff(t,1)
        assert g>0
        k,L = (2*g*t+d).as_content_primitive()
        squares.append((k*k/(4*g),1,L))
        P = s.expand(P-k*k*L**2/(4*g))
    assert not P.free_symbols and P>cut
    assert s.expand(F-P-sum(w*l*z**2 for w,l,z in squares))==0
    src=(Path(__file__).resolve().parents[1]/f"Squares{name}.lean").read_text()
    src=src.split(f"theorem cert{name}{m} ")[1].split("theorem")[0]
    for i,(w,l,z) in enumerate(squares):
        assert w>0
        if l!=1:
            assert all(l.subs(dict(zip(X,[0]*j+[1]*(4-j))))>=0 for j in range(5))
        term=f"sq_nonneg ({z})"
        if l!=1:
            term=f"mul_nonneg (show 0≤{l} by linarith) ({term})"
        assert f"have s{i}:={term}\n" in src
    print(f"{name:4} {m}  {len(squares):2} squares  constant {P}  above cut by {float(P-cut):.9f}")

def trial(a):
    l=(1-2*a)/3
    b,c,d=a+l,a+2*l,1-a
    chords=((a,c),(a,d),(b,d))
    charge=(b-l)*(2*b*l-l*l)+b*l*l-l**3/3
    S=2*part(a,c)+part(a,d)
    T=4*part(a,c)+2*part(c,d)+2*charge
    U=2*part(a,b)+part(b,c)
    for j,R in enumerate([0,S,T,U]):
        measured=sum(cost(edges)-Q(1,3) for edges in combinations(chords,j))
        assert measured<=R
        print(f"a={a}  open={j}  measured={measured}  upper={R}")
    return chords

def main():
    for name,u,v,cut,*cs in data:
        for m,center in enumerate(cs):
            recover(name,s.Rational(u,100),s.Rational(v,100),-s.Rational(cut,100000),m,center)
    a,x,y,z=Q(3,20),Q(23,60),Q(37,60),Q(17,20)
    layouts=[((a,x),(a,y),(a,z)), ((a,x),(x,y),(x,z))]
    for p in [Q(0),Q(19,50),Q(1,2),Q(7,10),Q(99,100),Q(1)]:
        q=1-p
        outer=part(a,x)+q*part(a,y)+q*q*part(a,z)+p*part(x,y)+p*q*part(x,z)+p*part(y,z)
        inner=part(a,x)+part(x,y)+q*part(x,z)+p*part(y,z)
        for edges,R in zip(layouts,[outer,inner]):
            assert energy(edges,p)==Q(1,3)+p*R
    for b in [Q(1169,10000),Q(117,1000),Q(1,10),Q(1,5),a]:
        chords=trial(b)
    half=energy(chords,Q(1,2))
    lower=Q(1,3)-Q(28075,200000)
    assert lower-half>Q(303,200000)>Q(43,2*14200)
    print("half energy",half,"hub floor",lower,"difference",lower-half)
    print("PASS")

if __name__=="__main__":
    main()
