"""Generate or verify the low-probability support and Bernstein certificates."""
from certify import *
c,d,p,t,u,v=s.symbols("c d p t u v")
def show(T):return str(T).replace('**','^')
def module(name,imports,src):
 path=root/(name+'.lean')
 text=(''.join(f'import {i}\n' for i in imports.split())+'''set_option autoImplicit false
set_option maxHeartbeats 16000000
namespace LimitPath
noncomputable section
variable {p a b c d : ℝ}
'''+src+'''
end
end LimitPath
''')
 if '--write' in sys.argv: path.write_text(text,encoding='utf8')
 else: assert path.read_text(encoding='utf8')==text
D=braid(u,v,a,b)
def gradient(t):
 return s.expand(s.diff(D,t)).subs({a:c,b:d})
G1,G2=map(gradient,(a,b))
def graddef(G):
 g=s.expand(G)
 f=g.coeff(u,1).coeff(v,0)
 return f'({show(g.subs({u:0,v:0}))})+\n  (u+v)*({show(f)})+\n  u*v*({show(g.coeff(u,1).coeff(v,1))})'
code=f'''
def ba (u v c d : ℝ) := {graddef(G1)}
def bb2 (u v c d : ℝ) := {graddef(G2)}

def surplus (u v a b c d : ℝ) := braidC u v a b-braidC u v c d-
  ba u v c d*(a-c)-bb2 u v c d*(b-d)-((a-c)^2+(b-d)^2)/4
'''
for ll,rr,n in [(0,0,'Zero'),(0,Q(1,5),'Mix'),(Q(1,5),Q(1,5),'Fifth')]:
 F=braid(ll,rr,a,b)
 code+=f'''
theorem support{n} (o : admissible a b) (h : admissible c d) :
    0≤surplus ({ll}) ({rr}) a b c d := by
  obtain ⟨g,i,j⟩:=o
  obtain ⟨k,l,m⟩:=h
'''
 H=s.hessian(F,(a,b))/2-s.eye(2)/4
 vtx=[(0,0),(0,Q(1,3)),(Q(1,2),Q(1,2))]
 lambdas=(1+a-3*b,3*(b-a),2*a)
 for j,(L,pt) in enumerate(zip(lambdas,vtx)):
    M=H.subs(dict(zip((a,b),pt)))
    assert M[0,0]>0 and M.det()>0
    T=(M[0,0]*(a-c)+M[0,1]*(b-d)).as_content_primitive()[1]
    code+=f'''  have h{j} : 0≤{show(L+2*L.subs({a:c,b:d}))}:=by linarith
  have w{j}:=mul_nonneg h{j} (sq_nonneg ({show(T)}))
  have z{j}:=mul_nonneg h{j} (sq_nonneg (b-d))
'''
 code+='''  unfold surplus ba bb2 braidC symS symT symU lineS pairSum lineU part gain charge
  linarith only [w0,z0,w1,z1,w2,z2]
'''
code+='''
theorem support (o : admissible a b) (h : admissible c d) (hp : 0≤p) (ht : p≤1/5) :
    braidC p p c d-(ba p p c d)^2-(bb2 p p c d)^2≤braidC p p a b := by
  let S:=fun u v=>surplus u v a b c d
  have l:=supportZero o h
  have m:=supportMix o h
  have r:=supportFifth o h
  have e : S p p=(1-5*p)^2*S 0 0+10*p*(1-5*p)*S 0 (1/5)+(5*p)^2*S (1/5) (1/5) := by
    unfold S surplus ba bb2 braidC;ring
  have v : 0≤1-5*p := by linarith
  have y : 0≤S p p := by
    rw [e]
    exact add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) l) (mul_nonneg (by positivity) m))
      (mul_nonneg (sq_nonneg _) r)
  unfold S surplus at y
  linarith only [y,sq_nonneg (ba p p c d+(a-c)/2),sq_nonneg (bb2 p p c d+(b-d)/2)]
#print axioms support
'''
module('Support','WideFormula',code)
C,D=t-Q('0.15634')*p,t+Q('0.38668')*p
A,X,Y,Z=t-Q('0.02526')*p,1-t-Q('0.48747')*p,1-t-Q('0.02456')*p,1-t+Q('0.30909')*p
def center(G):
    return G.subs({u:p,v:p,c:C,d:D})
E=s.expand(braid(p,p,C,D)-center(G1)**2-center(G2)**2-hub(p,p,(A,X,Y,Z)))
quot,rem=s.div(E,4*t**2+4*t-1,t)
P=s.cancel(rem/p**2).expand()
assert s.degree(P,p)==6 and P.is_polynomial(p,t)
coefs=[sum(s.binomial(k,i)/s.binomial(6,i)*P.coeff(p,i)/5**i for i in range(k+1)) for k in range(7)]
st=''
terms=[]
for k,r in enumerate(coefs):
    low=min(r.subs(t,j) for j in [Q('0.20710'),Q('0.20711')])
    print(k,low,float(low))
    assert low>Q(3,10000) and s.degree(r,t)<=1
    r-=Q(3,10000)
    st+=f'  have c{k} : 0<({show(r)}) :=by linarith only [ht0]\n'
    terms.append(f'{s.binomial(6,k)}*(5*p)^{k}*(1-5*p)^{6-k}*({show(r)})')
def coords(V):
    return ' '.join('('+show(r)+')' for r in V)
T=coords((C,D))
W=coords((A,X,Y,Z))
poly='+\n      '.join(terms)
body=f'''
theorem small_gap {{t : ℝ}} (ht0 : 20710/100000≤t)
    (heq : 4*t^2+4*t-1=0) (hp : 0<p) (ht : p≤1/5) :
    starC false p p {W}+3/10000*p^2 <
    braidC p p {T} -
    (ba p p {T})^2 -
    (bb2 p p {T})^2 := by
  have h : 0≤1-5*p :=by linarith
{st}  apply sub_pos.mp
  have z : (4*t^2+4*t-1)*({show(quot)})=0 :=by rw [heq,zero_mul]
  have e :
    braidC p p {T} -
    (ba p p {T})^2 -
    (bb2 p p {T})^2 -
    (starC false p p {W}+3/10000*p^2) =
    p^2*({poly}) := by
    unfold ba bb2 braidC symS symT symU lineS pairSum lineU charge
    simp only [starC,Bool.false_eq_true,if_false,part,gain]
    linarith only [z]
  rw [e]
  simp only [pow_zero,mul_one]
  positivity

theorem small_rate (hp : 0<p) (ht : p≤1/5) :
    ∃ u∈hubSet,∀ v∈wideSet,energy u p+3/10000*p^3<energy v p := by
  let t:=(Real.sqrt 2-1)/2
  have h0 : 20710/100000≤t :=by
    unfold t
    nlinarith [Real.sq_sqrt (show (0:ℝ)≤2 by norm_num),Real.sqrt_nonneg 2]
  have h1 : t≤20711/100000 :=by
    unfold t
    nlinarith [Real.sq_sqrt (show (0:ℝ)≤2 by norm_num),Real.sqrt_nonneg 2]
  have he : 4*t^2+4*t-1=0 :=by
    unfold t
    linarith [Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)]
  have h : Ordered4 {W} := by
    unfold Ordered4
    constructor <;> repeat' first | constructor | linarith
  have g : admissible {T} :=by
    unfold admissible
    exact ⟨by linarith,by linarith,by linarith⟩
  refine ⟨_,outer_hub h,?_⟩
  rintro v ⟨x,y,o,rfl⟩
  rw [outer_cost h,(formula o p).2]
  linarith only [mul_lt_mul_of_pos_left ((small_gap h0 he hp ht).trans_le (support o g hp.le ht)) hp]

theorem small_dom (hp : 0<p) (ht : p≤1/5) : dominates hubSet wideSet p := by
  obtain ⟨u,k,e⟩:=small_rate hp ht
  refine ⟨u,k,?_⟩
  intro v o
  linarith only [e v o,show 0<3/10000*p^3 by positivity]
#print axioms small_rate
#print axioms small_gap
#print axioms small_dom
'''
module('Start','Families Support',body)
