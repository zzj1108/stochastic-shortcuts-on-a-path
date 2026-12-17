import Linearize
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
def ca := (1732-1261*Real.sqrt 2)/294
def cx := (8787*Real.sqrt 2-11920)/2058
def cy := (13233*Real.sqrt 2-18748)/2058
def cz := (3957*Real.sqrt 2-8896)/2058

theorem coeff_exact :
    ca=correction 0 0 (-V) 0 V ∧ cx=sysB ca (hX 0 0 (-V) 0 V) ∧
    cy=sysB ca (hY 0 0 (-V) 0 V) ∧ cz=sysB ca (hZ 0 0 (-V) 0 V) := by
  apply solve_star (a:=hA 0 0 (-V) 0 V) (b:=hX 0 0 (-V) 0 V)
    (c:=hY 0 0 (-V) 0 V) (d:=hZ 0 0 (-V) 0 V)
  all_goals
    simp only [ca,cx,cy,cz,hA,hX,hY,hZ,mL,mR,sL,sR,qL,qR,diag,tipC,m2,V,τ]
    linarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]

theorem coeff_order : cz < ca ∧ ca < cy ∧ cy < 0 ∧ 0 < cx := by
  have a:=Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have b:=Real.sqrt_nonneg 2
  have c : 141421/100000 < Real.sqrt 2 := by nlinarith
  have d : Real.sqrt 2 < 141422/100000 := by nlinarith
  unfold ca cx cy cz
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [c,d]
#print axioms coeff_exact
#print axioms coeff_order
end
end LimitPath
