import Distance32
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
namespace LimitPath
noncomputable section
namespace Spread32

variable {u v : Table} {x y z t d : ℝ}

theorem near_gap (h : Band x y z t) (o : Bounded u) (w : Bounded v)
    (hb : Bracket u (0 + 2*(6*(d + 1/10^36)))) (hw : Test v) (hd : 0≤d)
    (b : basePrice v + 1/10^34 + 16/10000*d^2 ≤ basePrice u) :
    bill v (P+x) (P+y) (P+z) + 1/10^34 + 16/10^6*t ≤ bill u (P+x) (P+y) (P+z) := by
  have f := compare_lin h hb hw (by positivity)
  have i := (abs_le.mp (residue_bound h o)).1
  have j := (abs_le.mp (residue_bound h w)).2
  unfold residue at i j
  have g := mul_le_mul_of_nonneg_right h.small h.bounds.1
  have a := sq_nonneg (d-11250*t)
  linarith only [i,j,b,f,g,a,h.bounds.1]

theorem far_gap (h : Band x y z t) (o : Bounded u) (w : Bounded v)
    (b : basePrice v + 1/1000 ≤ basePrice u) :
    bill v (P+x) (P+y) (P+z) + 1/10^34 + 16/10^6*t ≤ bill u (P+x) (P+y) (P+z) := by
  have i := (abs_le.mp (residue_bound h o)).1
  have j := (abs_le.mp (residue_bound h w)).2
  unfold residue at i j
  have g := mul_le_mul_of_nonneg_right h.small h.bounds.1
  linarith only [i,j,b,g,h.small,(abs_le.mp (lin_bound h o)).1,(abs_le.mp (lin_bound h w)).2]

#print axioms near_gap
#print axioms far_gap
end Spread32
end
end LimitPath
