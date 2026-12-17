import Barriers
import Families
set_option autoImplicit false
set_option maxHeartbeats 16000000
namespace LimitPath
noncomputable section
variable {a b c d p : ℝ}
def deficit (u v a b c d : ℝ) :=
  braidC u v a b+braidC u v c d-2*braidC u v ((a+c)/2) ((b+d)/2)-((a-c)^2+(b-d)^2)/32

theorem midZero (o : admissible a b) (h : admissible c d) :
    0≤deficit (0) (0) a b c d := by
  obtain ⟨g,i,j⟩:=o
  obtain ⟨k,l,m⟩:=h
  have h0 : 0≤a - 3*b + c - 3*d + 2:=by linarith
  have w0:=mul_nonneg h0 (sq_nonneg (39*a - 8*b - 39*c + 8*d))
  have z0:=mul_nonneg h0 (sq_nonneg (b-d))
  have h1 : 0≤-3*a + 3*b - 3*c + 3*d:=by linarith
  have w1:=mul_nonneg h1 (sq_nonneg (a - c))
  have z1:=mul_nonneg h1 (sq_nonneg (b-d))
  have h2 : 0≤2*a + 2*c:=by linarith
  have w2:=mul_nonneg h2 (sq_nonneg (47*a + 16*b - 47*c - 16*d))
  have z2:=mul_nonneg h2 (sq_nonneg (b-d))
  unfold deficit braidC symS symT symU lineS pairSum lineU part gain charge
  linarith only [w0,z0,w1,z1,w2,z2]

theorem midMix (o : admissible a b) (h : admissible c d) :
    0≤deficit (0) (1/2) a b c d := by
  obtain ⟨g,i,j⟩:=o
  obtain ⟨k,l,m⟩:=h
  have h0 : 0≤a - 3*b + c - 3*d + 2:=by linarith
  have w0:=mul_nonneg h0 (sq_nonneg (4*a - b - 4*c + d))
  have z0:=mul_nonneg h0 (sq_nonneg (b-d))
  have h1 : 0≤-3*a + 3*b - 3*c + 3*d:=by linarith
  have w1:=mul_nonneg h1 (sq_nonneg (151*a - 10*b - 151*c + 10*d))
  have z1:=mul_nonneg h1 (sq_nonneg (b-d))
  have h2 : 0≤2*a + 2*c:=by linarith
  have w2:=mul_nonneg h2 (sq_nonneg (29*a + 10*b - 29*c - 10*d))
  have z2:=mul_nonneg h2 (sq_nonneg (b-d))
  unfold deficit braidC symS symT symU lineS pairSum lineU part gain charge
  linarith only [w0,z0,w1,z1,w2,z2]

theorem midHalf (o : admissible a b) (h : admissible c d) :
    0≤deficit (1/2) (1/2) a b c d := by
  obtain ⟨g,i,j⟩:=o
  obtain ⟨k,l,m⟩:=h
  have h0 : 0≤a - 3*b + c - 3*d + 2:=by linarith
  have w0:=mul_nonneg h0 (sq_nonneg (46*a - 13*b - 46*c + 13*d))
  have z0:=mul_nonneg h0 (sq_nonneg (b-d))
  have h1 : 0≤-3*a + 3*b - 3*c + 3*d:=by linarith
  have w1:=mul_nonneg h1 (sq_nonneg (145*a - 16*b - 145*c + 16*d))
  have z1:=mul_nonneg h1 (sq_nonneg (b-d))
  have h2 : 0≤2*a + 2*c:=by linarith
  have w2:=mul_nonneg h2 (sq_nonneg (21*a + 2*b - 21*c - 2*d))
  have z2:=mul_nonneg h2 (sq_nonneg (b-d))
  unfold deficit braidC symS symT symU lineS pairSum lineU part gain charge
  linarith only [w0,z0,w1,z1,w2,z2]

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
