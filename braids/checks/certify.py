"""Reconstruct the rational lower bounds and generate their Lean proofs.

Run with --write to regenerate, or without arguments to check the committed files.
No numerical optimizer is used by this script.
"""
from itertools import combinations
from pathlib import Path
import sys
import sympy as s
Q=s.Rational
root=Path(__file__).resolve().parents[1]
a,x,y,z,b=s.symbols('a x y z b')
X=(a,x,y,z)
L=Q('0.222276269517')
U=Q('0.222276269518')
J=Q('0.22218')
K=Q('0.22238')
N=Q('0.27')
R=Q('0.38')
H0=tuple(Q(t,10**11) for t in (20097487143,68466824089,78652335620,85856097976))
B0=tuple(Q(t,10**11) for t in (17307301117,29280389301))
B1=Q('0.1645'),Q('0.3197')
def fence(t):
    return -Q('0.34003956')+Q('.265')*(t-Q('.22227627'))
def part(l,r):
    t=r-l
    return -t*(1-t)/2-t**3/12+t*(l+r-1)**2/2
def braid(u,v,A,D):
    m=(1+A-D)/2
    l=m-A
    k=(m-l)*(2*m*l-l*l)+m*l*l-l**3/3-(m-D)**3/3
    S=2*part(A,1-D)+part(A,1-A)
    T=4*part(A,1-D)+2*part(A,D)+2*k
    V=2*part(A,D)+part(D,1-D)
    return (1-u)*(1-v)*S+((u+v)/2-u*v)*T+u*v*V
def weights(u,v):
    p=(u+v)/2
    return 1,1-p,(1-u)*(1-v),p,p-u*v,p
def hub(u,v,C):
    return sum(w*part(l,r) for w,(l,r) in zip(weights(u,v),combinations(C,2)))

def complete(P,variables):
    P=s.expand(P)
    terms=[]
    for t in variables:
        g=P.coeff(t,2)
        d=P.coeff(t,1)
        assert g.is_positive
        k,f=(2*g*t+d).as_content_primitive()
        terms.append((k*k/(4*g),f))
        P=s.expand(P-k*k*f**2/(4*g))
    assert not P.free_symbols and P>0, P
    return P,terms

def hub_cert(u,v,C,side,cut):
    F=hub(u,v,X)-cut
    sub=dict(zip(X,C))
    lo=[0,0,0,0] if side==0 else [0,Q(1,2),Q(1,2),Q(1,2)]
    hi=[Q(1,2),Q(1,2),1,1] if side==0 else [1,1,1,1]
    _,q,qq,*_=weights(u,v)
    terms=[]
    for i,w in enumerate([1+q+qq,qq,q,1]):
        t,Lt=(a,hi[0]) if i==0 else (1-X[i],1-lo[i])
        terms.append((w*Q(2,3),Lt-t,t-t.subs(sub)))
    for w,(i,j) in zip(weights(u,v),combinations(range(4),2)):
        t=X[j]-X[i]
        terms.append((w*Q(1,4),hi[j]-lo[i]-t,t-t.subs(sub)))
    res,sq=complete(F-sum(w*l*t*t for w,l,t in terms),X)
    terms.extend((k,1,h) for k,h in sq)
    assert s.expand(F-res-sum(w*l*t*t for w,l,t in terms))==0
    return res,terms

def braid_cert(u,v,C,cut):
    F=s.expand(braid(u,v,a,b)-cut)
    vtx=[(0,0),(0,Q(1,3)),(Q(1,2),Q(1,2))]
    lambdas=(1+a-3*b,3*(b-a),2*a)
    D=s.Matrix([a-C[0],b-C[1]])
    Hess=s.hessian(F,(a,b))
    at=dict(zip((a,b),C))
    linear=F.subs(at)+sum(F.diff(t).subs(at)*(t-at[t]) for t in (a,b))
    terms=[]
    remainders=[]
    for vertex,l in zip(vtx,lambdas):
        mat=(2*Hess.subs(at)+Hess.subs(dict(zip((a,b),vertex))))/6
        P=linear+(D.T*mat*D)[0]
        r,sq=complete(P,(a,b))
        terms.extend((k,l,h) for k,h in sq)
        remainders.append(r)
    const=min(remainders)
    for l,r in zip(lambdas,remainders):
        if r>const: terms.append((r-const,l,1))
    assert s.expand(F-const-sum(w*l*t*t for w,l,t in terms))==0
    return const,terms

def short(*args):
    return tuple(Q(t,10**6) for t in args)

B2=short(169827,302852)
specs=[
 ('QuarterHub',Q(1,4),Q(1,4),short(199495,671316,784413,862836),'bQuarter'),
 ('EdgeHub',U,U,H0,'bRef'),
 ('MixHub',U,N,short(199692,673017,784708,862313),'bRef'),
 ('EndHub',N,N,short(198333,661692,782683,865600),'bRef'),
 ('FarHub',N,R,short(194614,634429,776888,872145),'bFar'),
 ('MarkHub',K,K,short(200970,684618,786516,858578),'fence'),
 ('EdgeBraid',L,L,B0,'hRef'),
 ('MixBraid',Q(1,5),L,short(174432,288675),'hRef'),
 ('EndBraid',Q(1,5),Q(1,5),short(175839,284443),'hRef'),
 ('MarkBraid',J,J,short(173085,292768),'fence')]
names={Q(1,4):'(1/4)',L:'lowCut',U:'highCut',J:'leftMark',K:'rightMark',N:'(27/100)',R:'(19/50)',Q(1,5):'(1/5)'}
def make(spec):
    name,u,v,C,ref=spec
    isH=name.endswith('Hub')
    P,S=names[u],names[v]
    target=ref+' '+P+' '+S
    if ref=='fence':
        target='fence '+P+'+1/5000000'
        cut=fence(u)+Q(1,5000000)
    elif ref=='bQuarter':
        cut=braid(u,v,*B2)+Q(1,3750)
        target+='+1/3750'
    elif ref=='hRef':
        cut=hub(u,v,H0)
    else:
        cut=braid(u,v,*(B0 if ref=='bRef' else B1))
    domain='Ordered4 a x y z' if isH else 'admissible a b'
    rhs=f'starC false {P} {S} a x y z' if isH else f'braidC {P} {S} a b'
    code=f"""import Benchmarks
set_option autoImplicit false
set_option maxHeartbeats 18000000
namespace LimitPath
noncomputable section
variable {{{'a x y z' if isH else 'a b'} : ℝ}}

theorem lower{name} (o : {domain}) :
    {target} < {rhs} := by
"""
    if ref=='bQuarter':
        code=code.replace('theorem lowerQuarterHub','def bQuarter (u v : ℝ) := braidC u v (169827/1000000) (302852/1000000)\n\ntheorem lowerQuarterHub')
    if isH:
        code+='  obtain ⟨ha,hx,hy,hz,ht⟩:=o\n  rcases le_total x (1/2) with side|side\n'
    else: code+='  obtain ⟨ha,hb,hc⟩:=o\n'
    for side in range(2 if isH else 1):
        res,terms=hub_cert(u,v,C,side,cut) if isH else braid_cert(u,v,C,cut)
        print(name,side,len(terms),f'{float(res):.8e}',flush=True)
        prefix='    ' if isH else '  '
        for i,(w,h,t) in enumerate(terms):
            assert w>0
            proof=f'sq_nonneg ({t})'
            if h!=1:
                proof=f'mul_nonneg (show 0≤{h} by linarith) ({proof})'
            code+=('  · ' if isH and i==0 else prefix)+f'have s{i}:={proof}\n'
        extra=','.join(dict.fromkeys(n for n in (P,S,ref) if n[0]!='('))
        code+=prefix+'simp only ['+extra+',starC,Bool.false_eq_true,if_false,braidC,symS,symT,symU,\n'+prefix+'  lineS,lineU,pairSum,charge,part,gain]\n'
        code+=prefix+'linarith only ['+','.join('s'+str(i) for i in range(len(terms)))+']\n'
    code+=f'#print axioms lower{name}\nend\nend LimitPath\n'
    return code
if __name__=='__main__':
    for spec in specs:
        src=make(spec)
        path=root/(spec[0]+'.lean')
        if '--write' in sys.argv:
            path.write_text(src,encoding='utf-8')
        else:
            assert path.read_text(encoding='utf-8')==src
