"""Run in a Python interpreter with SymPy and assertions enabled."""
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import product
from algebra import Q,h,part,calc,coeff,cert,C,C0,Z,F0,a,b,c,d,s
from integration import cost,energy

if not __debug__:
    raise RuntimeError('Enable Python assertions')
V=[a,b,c,d]
R=Q(1,1000)
K=[Q(i,10**12) for i in [174770954648,281288827615,681191163258,832688881121]]
def dec(v):
    with localcontext() as ctx:
        ctx.prec=30
        q=Fraction(v)
        return str(Decimal(q.numerator)/Decimal(q.denominator))

def plan(P,x,y):
    A,B,C,D=P
    return tuple(tuple(map(Fraction,edge)) for edge in [(A,C),(x,y),(B,D)])
def sample(P,x,y,p):
    return Q(energy(plan(P,x,y),Fraction(p)))
def quart(P):
    return Q(1,3)+F0.subs(dict(zip(V,P)))/4

for inward in [0,1]:
    H=calc(inward)
    n=0
    for i,j,k,l in product(range(7),repeat=4):
        if not i<=j<=k<=l:continue
        if j-i>l-k or inward and j-i>k-j:continue
        L,U,X,Y=[Q(z,6) for z in [i,j,k,l]]
        A,B=(L,U) if inward else (U,L)
        value=Q(cost(tuple(tuple(map(Fraction,T)) for T in [(A,X),(B,Y)])))
        pred=Q(1,3)+part(A,X)+part(X,Y)+(U-L)*H.subs({a:A,c:X,d:Y,s:U-L})
        assert value==pred
        n+=1
    print('Inward' if inward else 'Outward','two open chords, exact grid matches',n)
    for flip in [0,1]:
        co=C(flip)
        bounds=[Q((cert(f,co+[co[-1],R],[R]*6,Z)*10**5)//1,10**5) for f in coeff(inward)]
        def lower(p):
            A,B,D=bounds
            return (1-p)**2*A+p*(1-p)*B+p*p*D
        A,B,D=bounds
        assert A-B+D<0
        m=min(lower(Q(6,25)),lower(Q(13,50)))
        assert m>Q(3,1000)
        print('reflected',flip,'rates',*[int(100000*t) for t in bounds],'min',m,dec(m))

H=h.hessian(F0,V)
rows=[]
for i in range(4):
    row=sum(H[i,:])
    lo=cert(row,C0,[R]*4,V)
    assert lo>Q(1,3)
    rows.append(lo)
    for j in range(4):
        if i!=j:assert cert(-H[i,j],C0,[R]*4,V)>0
print('Hessian row bounds',*[dec(k) for k in rows])
assert quart(K)==Q(47998431481583441913928919278961370553,192000000000000000000000000000000000000)
g=[F0.diff(i).subs(dict(zip(V,K))) for i in V]
assert 3*sum(t*t for t in g)<Q(1,10**24)
print('gradient at K',*g)
for P in [C0,K]:
    got=sample(P,P[0],P[3],Q(1,4))
    assert got==quart(P)
    print('exact energy',got,dec(got))
assert quart(C0)-quart(K)>Q(1,10**14)
print('rational improvement',dec(quart(C0)-quart(K)))
count=0
for t,u in product([-R,0,R],repeat=2):
    if t==0 and u==0:continue
    for p in [Q('0.24'),Q('0.25'),Q('0.26')]:
        gain=sample(C0,C0[0]+t,C0[3]+u,p)-sample(C0,C0[0],C0[3],p)
        assert gain>Q(3,1000)*p*(abs(t)+abs(u))
        count+=1
print('one or both shared sites split, exact samples',count)
print('All checks passed.')
