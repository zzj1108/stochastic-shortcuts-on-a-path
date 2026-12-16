import WideFormula
set_option autoImplicit false
set_option maxHeartbeats 16000000
namespace LimitPath
noncomputable section
variable {p a b c d : ℝ}

def ba (u v c d : ℝ) := (-c^2/2 + 3*c*d + 5*c + 3*d^2/2 - d - 1)+
  (u+v)*(-41*c^2/8 - 5*c*d/4 + 5*c/4 - d^2/8 - 3*d/4 + 5/8)+
  u*v*(33*c^2/4 - 7*c*d/2 - 3*c/2 + d^2/4 + d/2 - 1/4)
def bb2 (u v c d : ℝ) := (3*c^2/2 + 3*c*d - c - 5*d^2/2 + 3*d - 1/2)+
  (u+v)*(-5*c^2/8 - c*d/4 - 3*c/4 + 35*d^2/8 - 11*d/4 + 1/8)+
  u*v*(-7*c^2/4 + c*d/2 + c/2 - 7*d^2/4 + 5*d/2 - 1/4)

def surplus (u v a b c d : ℝ) := braidC u v a b-braidC u v c d-
  ba u v c d*(a-c)-bb2 u v c d*(b-d)-((a-c)^2+(b-d)^2)/4

theorem supportZero (o : admissible a b) (h : admissible c d) :
    0≤surplus (0) (0) a b c d := by
  obtain ⟨g,i,j⟩:=o
  obtain ⟨k,l,m⟩:=h
  have h0 : 0≤a - 3*b + 2*c - 6*d + 3:=by linarith
  have w0:=mul_nonneg h0 (sq_nonneg (9*a - 2*b - 9*c + 2*d))
  have z0:=mul_nonneg h0 (sq_nonneg (b-d))
  have h1 : 0≤-3*a + 3*b - 6*c + 6*d:=by linarith
  have w1:=mul_nonneg h1 (sq_nonneg (a - c))
  have z1:=mul_nonneg h1 (sq_nonneg (b-d))
  have h2 : 0≤2*a + 4*c:=by linarith
  have w2:=mul_nonneg h2 (sq_nonneg (11*a + 4*b - 11*c - 4*d))
  have z2:=mul_nonneg h2 (sq_nonneg (b-d))
  unfold surplus ba bb2 braidC symS symT symU lineS pairSum lineU part gain charge
  linarith only [w0,z0,w1,z1,w2,z2]

theorem supportMix (o : admissible a b) (h : admissible c d) :
    0≤surplus (0) (1/5) a b c d := by
  obtain ⟨g,i,j⟩:=o
  obtain ⟨k,l,m⟩:=h
  have h0 : 0≤a - 3*b + 2*c - 6*d + 3:=by linarith
  have w0:=mul_nonneg h0 (sq_nonneg (95*a - 23*b - 95*c + 23*d))
  have z0:=mul_nonneg h0 (sq_nonneg (b-d))
  have h1 : 0≤-3*a + 3*b - 6*c + 6*d:=by linarith
  have w1:=mul_nonneg h1 (sq_nonneg (34*a - b - 34*c + d))
  have z1:=mul_nonneg h1 (sq_nonneg (b-d))
  have h2 : 0≤2*a + 4*c:=by linarith
  have w2:=mul_nonneg h2 (sq_nonneg (46*a + 17*b - 46*c - 17*d))
  have z2:=mul_nonneg h2 (sq_nonneg (b-d))
  unfold surplus ba bb2 braidC symS symT symU lineS pairSum lineU part gain charge
  linarith only [w0,z0,w1,z1,w2,z2]

theorem supportFifth (o : admissible a b) (h : admissible c d) :
    0≤surplus (1/5) (1/5) a b c d := by
  obtain ⟨g,i,j⟩:=o
  obtain ⟨k,l,m⟩:=h
  have h0 : 0≤a - 3*b + 2*c - 6*d + 3:=by linarith
  have w0:=mul_nonneg h0 (sq_nonneg (247*a - 64*b - 247*c + 64*d))
  have z0:=mul_nonneg h0 (sq_nonneg (b-d))
  have h1 : 0≤-3*a + 3*b - 6*c + 6*d:=by linarith
  have w1:=mul_nonneg h1 (sq_nonneg (859*a - 46*b - 859*c + 46*d))
  have z1:=mul_nonneg h1 (sq_nonneg (b-d))
  have h2 : 0≤2*a + 4*c:=by linarith
  have w2:=mul_nonneg h2 (sq_nonneg (195*a + 68*b - 195*c - 68*d))
  have z2:=mul_nonneg h2 (sq_nonneg (b-d))
  unfold surplus ba bb2 braidC symS symT symU lineS pairSum lineU part gain charge
  linarith only [w0,z0,w1,z1,w2,z2]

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

end
end LimitPath
