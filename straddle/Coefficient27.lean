import Boundary26
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a b c x y z t p r : ℝ} {u v : Trio}
variable {h q s d : ℝ} {i j k : Fin 3}
variable {w : Vec3} {l m : Fin 3}
open Filter Topology

def mu27 := 1417292/50421 - 518849*Real.sqrt 2/33614

def num27 (p a x y z : ℝ) : ℝ :=
  (9*V^2/4 - 3*V*a/2 - V*diag - 5*V*z/2 + 2*V*τ + 2*V - a*m2 - diag*y + 2*diag*z + 3*y - 4*z*τ - 3*z)+
  p*(-9*V^2/4 + 3*V*a - 3*V*x/2 - 9*V*y/2 + 3*V*z + a*m2 + 3*a*y/2 - 3*a*z/2 - diag*z - x + 5*y^2/4 - 5*z^2/4 + 2*z*τ + z)+
  p^2*(-3*V*a/2 + 3*V*x - 3*V*z/2 - 3*a^2/4 - 3*a*y/2 + 3*a*z + 3*x*y/2 - 3*x*z/2 - y^2/2 - 3*y*z + 3*z^2/4)+
  p^3*(3*a^2/4 - 3*a*z/2 - 3*x^2/4 + 3*x*z/2)

theorem polynomial27 (p a x y z : ℝ) :
    hY p (p*a) (-V+p*x) (p*y) (V+p*z) - hZ p (p*a) (-V+p*x) (p*y) (V+p*z) =
    hY 0 0 (-V) 0 V-hZ 0 0 (-V) 0 V+p*num27 p a x y z := by
  unfold hY hZ sR sL mR qR qL num27
  ring

theorem at_zero27 : num27 0 ca cx cy cz/diag=mu27 := by
  rw [div_eq_iff diag_pos.ne']
  simp only [num27,mul_zero,zero_mul,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,add_zero,
    ca,cx,cy,cz,V,τ,diag,m2,mu27]
  linarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]

theorem mu_pos27 : 6<mu27 ∧ mu27<7 := by
  have a0:=Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have b0:=Real.sqrt_nonneg 2
  have l0 : 7/5<Real.sqrt 2:=by nlinarith
  have h0 : Real.sqrt 2<10/7:=by nlinarith
  unfold mu27
  constructor <;> linarith

theorem diff27 (v : Input5) :
    (predicted v).2.2.2-(predicted v).2.2.1=(apply5 hY v-apply5 hZ v)/diag := by
  simp only [predicted,sysB];ring

theorem quotient27 (hp : Tiny p) (h0 : Canonical p a x y z) :
    (z-y-V*p-lambda26*p^2)/p^3=
    num27 p ((a-A)/p^2) ((x-(B-V*p))/p^2) ((y-B)/p^2) ((z-(B+V*p))/p^2)/diag := by
  have l0:=diff27 (input5 p a x y z)
  rw [predicted_exact hp h0] at l0
  have k0:=diff27 (0,0,-V,0,V)
  rw [predicted_zero] at k0
  simp only [apply5,output4,input5] at l0 k0
  have v0:=hp.1
  have m0:=polynomial27 p ((a-A)/p^2) ((x-(B-V*p))/p^2) ((y-B)/p^2) ((z-(B+V*p))/p^2)
  rw [show p*((a-A)/p^2)=(a-A)/p by field_simp;ring,
    show -V+p*((x-(B-V*p))/p^2)=(x-B)/p by field_simp;ring,
    show p*((y-B)/p^2)=(y-B)/p by field_simp;ring,
    show V+p*((z-(B+V*p))/p^2)=(z-B)/p by field_simp;ring] at m0
  rw [m0,add_div,←k0] at l0
  rw [show (z-y-V*p-lambda26*p^2)/p^3=
    (((z-(B+V*p))/p^2-(y-B)/p^2)-(cz-cy))/p by unfold lambda26;field_simp;ring,l0]
  field_simp [diag_pos.ne'];ring

#print axioms at_zero27
#print axioms quotient27
end
end LimitPath
