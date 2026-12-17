import Jet28
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
open Filter Topology
variable {a x y z p c : ℝ}

def rA28 (p a x y z : ℝ) : ℝ :=
  (-3*V^2/2 - V*m2 - 3*V*x/2 + 3*V*z/2 - 3*a*diag + m2*y + 2*m2*z)+
  p^1*(3*V^2/4 + 3*V*a - 3*V*z - 15*a^2/4 + a*diag - 3*a*x/2 - 3*a*y/2 - 3*a*z/2 - m2*z + 3*x^2/4 + 3*y^2/4 + 3*z^2/4)+
  p^2*(-3*V*a/2 + 3*V*z/2 + 15*a^2/4 + 3*a*y/2 + 3*a*z - 3*y^2/4 - 3*z^2/2)+
  p^3*(-5*a^2/4 - 3*a*z/2 + 3*z^2/4)

theorem expandA28 (p a x y z : ℝ) :
    hA p (p*a) (-V+p*x) (p*y) (V+p*z) = hA 0 0 (-V) 0 V + p*rA28 p a x y z := by
  simp only [hA,sL,sR,mR,mL,qL,qR,rA28]
  ring

def rX28 (p a x y z : ℝ) : ℝ :=
  (-V^2/4 - 3*V*a/2 - 5*V*x/2 - 2*V*τ + 2*V - 4*x*τ + 2*x - y - z)+
  p^1*(-V^2 + 7*V*x/2 + 3*V*y/2 + 3*V*z - 3*a^2/4 + 3*a*x/2 + 5*x^2/4 + 2*x*τ - x + z)+
  p^2*(-V*x - 3*V*z - 5*x^2/2 - 3*x*y/2 - 3*x*z/2 + 3*y^2/4 + 3*z^2/4)+
  p^3*(5*x^2/4 + 3*x*z/2 - 3*z^2/4)

theorem expandX28 (p a x y z : ℝ) :
    hX p (p*a) (-V+p*x) (p*y) (V+p*z) = hX 0 0 (-V) 0 V + p*rX28 p a x y z := by
  simp only [hX,sL,sR,mR,mL,qL,qR,rX28]
  ring

def rY28 (p a x y z : ℝ) : ℝ :=
  (a*m2 - diag*y - x + 2*y - z)+
  p^1*(3*V*x/2 - 3*V*y + 3*V*z/2 - 3*a^2/4 + 3*a*y/2 + 5*y^2/4)+
  p^2*(3*a^2/4 - 3*a*y/2 - 3*x^2/4 + 3*x*y/2 - 5*y^2/4 - 3*y*z/2 + 3*z^2/4)+
  p^3*(0)

theorem expandY28 (p a x y z : ℝ) :
    hY p (p*a) (-V+p*x) (p*y) (V+p*z) = hY 0 0 (-V) 0 V + p*rY28 p a x y z := by
  simp only [hY,sL,sR,mR,mL,qL,qR,rY28]
  ring

def rZ28 (p a x y z : ℝ) : ℝ :=
  (-9*V^2/4 + 3*V*a/2 + V*diag + 5*V*z/2 - 2*V*τ - 2*V + 2*a*m2 - 2*diag*z - x - y + 4*z*τ + 2*z)+
  p^1*(9*V^2/4 - 3*V*a + 3*V*x + 3*V*y/2 - 3*V*z/2 - 3*a^2/4 - a*m2 + 3*a*z/2 + diag*z + x + 5*z^2/4 - 2*z*τ - z)+
  p^2*(3*V*a/2 - 3*V*x + 3*V*z/2 + 3*a^2/2 - 3*a*z - 3*x^2/4 + 3*x*z/2 - 3*y^2/4 + 3*y*z/2)+
  p^3*(-3*a^2/4 + 3*a*z/2 + 3*x^2/4 - 3*x*z/2)

theorem expandZ28 (p a x y z : ℝ) :
    hZ p (p*a) (-V+p*x) (p*y) (V+p*z) = hZ 0 0 (-V) 0 V + p*rZ28 p a x y z := by
  simp only [hZ,sL,sR,mR,mL,qL,qR,rZ28]
  ring

def dA28 : ℝ := 1496/1029 - 1387*(Real.sqrt 2)/2058
def dX28 : ℝ := -1358128/50421 + 304935*(Real.sqrt 2)/16807
def dY28 : ℝ := 6610/7203 - 6435*(Real.sqrt 2)/4802
def dZ28 : ℝ := 487854/16807 - 281947*(Real.sqrt 2)/16807
theorem third_coords28 :
    dA28=sysA (rA28 0 ca cx cy cz) (rX28 0 ca cx cy cz) (rY28 0 ca cx cy cz) (rZ28 0 ca cx cy cz) ∧
    dX28=sysB dA28 (rX28 0 ca cx cy cz) ∧ dY28=sysB dA28 (rY28 0 ca cx cy cz) ∧
    dZ28=sysB dA28 (rZ28 0 ca cx cy cz) := by
  apply solve_star (a:=rA28 0 ca cx cy cz) (b:=rX28 0 ca cx cy cz)
    (c:=rY28 0 ca cx cy cz) (d:=rZ28 0 ca cx cy cz)
  all_goals
    simp only [rA28,rX28,rY28,rZ28,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_mul,add_zero,ca,cx,cy,cz,diag,m2,V,τ,dA28,dX28,dY28,dZ28]
    linarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]

#print axioms third_coords28
end
end LimitPath
