"""Rational certificates for the midpoint inequality on the admissible triangle."""
from certify import *
def show(t):
    return str(t).replace('**','^')
c,d=s.symbols('c d')
body='''import Barriers
import Families
set_option autoImplicit false
set_option maxHeartbeats 16000000
namespace LimitPath
noncomputable section
variable {a b c d p : ℝ}
def deficit (u v a b c d : ℝ) :=
  braidC u v a b+braidC u v c d-2*braidC u v ((a+c)/2) ((b+d)/2)-((a-c)^2+(b-d)^2)/32
'''
for u,v,name in [(0,0,'Zero'),(0,Q(1,2),'Mix'),(Q(1,2),Q(1,2),'Half')]:
    M=s.hessian(braid(u,v,a,b),(a,b))/4-s.eye(2)/32
    body+=f'''
theorem mid{name} (o : admissible a b) (h : admissible c d) :
    0≤deficit ({u}) ({v}) a b c d := by
  obtain ⟨g,i,j⟩:=o
  obtain ⟨k,l,m⟩:=h
'''
    for j,(A,B,L) in enumerate([(0,0,1+a-3*b),(0,Q(1,3),3*(b-a)),(Q(1,2),Q(1,2),2*a)]):
        H=M.subs({a:A,b:B})
        assert H[0,0]>0 and H.det()>0
        print(name,j,H[0,0],H.det())
        T=(H[0,0]*(a-c)+H[0,1]*(b-d)).as_content_primitive()[1]
        body+=f'''  have h{j} : 0≤{show(L+L.subs({a:c,b:d}))}:=by linarith
  have w{j}:=mul_nonneg h{j} (sq_nonneg ({show(T)}))
  have z{j}:=mul_nonneg h{j} (sq_nonneg (b-d))
'''
    body+='''  unfold deficit braidC symS symT symU lineS pairSum lineU part gain charge
  linarith only [w0,z0,w1,z1,w2,z2]
'''
body+='''
theorem midpoint_ineq (o : admissible a b) (h : admissible c d) (hp : 0≤p) (ht : p≤1/2) :
    0≤deficit p p a b c d := by
  let S:=fun u v=>deficit u v a b c d
  have l:=midZero o h
  have m:=midMix o h
  have r:=midHalf o h
  have e : S p p=(1-2*p)^2*S 0 0+4*p*(1-2*p)*S 0 (1/2)+(2*p)^2*S (1/2) (1/2) := by
    unfold S deficit braidC;ring
  have v : 0≤1-2*p := by linarith
  change 0≤S p p
  rw [e]
  exact add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) l) (mul_nonneg (by positivity) m))
      (mul_nonneg (sq_nonneg _) r)
#print axioms midpoint_ineq
end
end LimitPath
'''
path=root/'ConvexB.lean'
if '--write' in sys.argv: path.write_text(body,encoding='utf8')
else: assert path.read_text(encoding='utf8')==body
