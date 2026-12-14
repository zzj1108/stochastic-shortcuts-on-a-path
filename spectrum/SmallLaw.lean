import LawMixture
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace PathLaw

def tailConstant := 10+7*R
private theorem emptyMass {r : Branch} {y : ℝ} (h : 0<gradient r)
    (a : y≤offset r+L r*gradient r) : mass r 1 y 0=0 := by
  have l : (y-offset r)/gradient r≤L r := (div_le_iff₀ h).mpr (by linarith)
  simp only [mass,cut,zero_add,add_zero,sub_zero,one_mul,if_pos h]
  rw [max_eq_left (sub_nonpos.mpr ((min_le_right _ _).trans l)),zero_div]

private theorem posMass {r : Branch} {y : ℝ} (h : 0<gradient r)
    (a : offset r+L r*gradient r≤y) (b : y≤offset r+H r*gradient r) :
    mass r 1 y 0=((y-offset r)/gradient r-L r)/2 := by
  have l : L r≤(y-offset r)/gradient r := (le_div_iff₀ h).mpr (by linarith)
  have u : (y-offset r)/gradient r≤H r := (div_le_iff₀ h).mpr (by linarith)
  simp only [mass,cut,add_zero,sub_zero,one_mul,if_pos h,min_eq_right u,
    max_eq_right (sub_nonneg.mpr l)]

private theorem negMass {r : Branch} {y : ℝ} (h : gradient r<0)
    (a : y≤offset r+L r*gradient r) (b : offset r+H r*gradient r≤y) :
    mass r 1 y 0=(H r-(y-offset r)/gradient r)/2 := by
  have l : L r≤(y-offset r)/gradient r := (le_div_iff_of_neg h).mpr (by linarith)
  have u : (y-offset r)/gradient r≤H r := (div_le_iff_of_neg h).mpr (by linarith)
  simp only [mass,cut,add_zero,sub_zero,one_mul,if_neg (not_lt.mpr h.le),if_pos h,
    max_eq_right l,max_eq_right (sub_nonneg.mpr u)]

theorem small_cdf {y : ℝ} (lo : 0≤y) (hi : y≤R) : cdf y=y/tailConstant := by
  have a : mass e0 1 y 0=0 := by
    apply emptyMass <;> norm_num [gradient,offset,L,e0,readQ] <;> linarith [rb.1]
  have b : mass e2 1 y 0=0 := by
    apply emptyMass <;> norm_num [gradient,offset,L,e2,readQ] <;> nlinarith [rsq,rb.1]
  have c : mass e3 1 y 0=0 := by
    apply emptyMass <;> norm_num [gradient,offset,L,e3,readQ] <;> nlinarith [rsq,rb.1,rb.2]
  have g : 0<tailConstant := by unfold tailConstant;linarith [rb.1]
  have d : mass e1 1 y 0=y/tailConstant := by
    have z : gradient e1= -(tailConstant/2) := by
      norm_num [gradient,e1,readQ,tailConstant];ring
    have s : offset e1+H e1*gradient e1=0 := by
      norm_num [gradient,e1,offset,H,readQ];nlinarith [rsq]
    rw [negMass (by rw [z];linarith) (by norm_num [gradient,e1,offset,L,readQ];nlinarith [rsq,rb.1])
          (by rw [s];exact lo),z]
    rw [z] at s
    have ds : offset e1=H e1*tailConstant/2 := by linarith
    rw [ds,div_neg];field_simp [g.ne'];ring
  have e : mass o1 1 y 0=y/tailConstant := by
    have z : gradient o1=tailConstant/2 := by norm_num [gradient,o1,readQ,tailConstant]
    have s : offset o1+L o1*gradient o1=0 := by
      norm_num [gradient,o1,offset,L,readQ];nlinarith [rsq]
    rw [posMass (by rw [z];linarith) (by rw [s];exact lo)
          (by norm_num [gradient,o1,offset,H,readQ];nlinarith [rsq,rb.1]),z]
    rw [z] at s
    have ds : offset o1= -(L o1*tailConstant/2) := by linarith
    rw [ds];field_simp;ring
  have v : ¬atom<y := by unfold atom;linarith [rb.1]
  rw [jump_identity,if_neg v,add_zero]
  unfold background
  change ((mass e0 1 y 0+(mass e1 1 y 0+(mass e2 1 y 0+(mass e3 1 y 0+0))))+mass o1 1 y 0)/2=_
  rw [a,b,c,d,e];ring
#print axioms small_cdf
end PathLaw
