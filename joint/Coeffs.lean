import Outer
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace LimitPath
noncomputable section
def aa := (2-τ)/4
def bb := τ/2
def m1 := τ-1/2
def m2 := 1-3*τ/2
def V := (10-11*τ)/7
def W := (103*τ-58)/7

theorem param : 1/4≤aa ∧ aa≤1 ∧ 1/4≤bb ∧ bb≤1 ∧ 0<V ∧ V≤1 := by
  unfold aa bb V
  have t:=tau_bounds
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem weight : aa*V+bb*V=m1+2*m2 ∧ 1/100≤aa*V-m1 ∧ 1/100≤bb*V-m2 := by
  unfold aa bb V m1 m2
  have t := tau_eq
  have h := tau_bounds
  exact ⟨by linarith,by linarith,by linarith⟩

theorem constant_W : W=2*(aa+bb)*V^2 := by
  unfold W aa bb V
  have t := congrArg (fun x=>τ*x) tau_eq
  dsimp only at t
  linarith only [tau_eq,t]

theorem min_identity (x y : ℝ) :
    max 0 (|x|-min |x| |y|)+max 0 (|y|-min |x| |y|)=min |y-x| |x+y| := by
  rw [max_eq_right (sub_nonneg.mpr (min_le_left ..)),max_eq_right (sub_nonneg.mpr (min_le_right ..))]
  rcases le_total 0 x with h|h <;> rcases le_total 0 y with k|k
  · rw [abs_of_nonneg h,abs_of_nonneg k,abs_of_nonneg (by linarith : 0≤x+y),
      min_eq_left (abs_le.mpr ⟨by linarith,by linarith⟩ : |y-x|≤x+y)]
    rcases le_total x y with q|q
    · rw [min_eq_left q,abs_of_nonneg (by linarith : 0≤y-x)];ring
    · rw [min_eq_right q,abs_of_nonpos (by linarith : y-x≤0)];ring
  · rw [abs_of_nonneg h,abs_of_nonpos k,abs_of_nonpos (by linarith : y-x≤0),
      min_eq_right (abs_le.mpr ⟨by linarith,by linarith⟩ : |x+y|≤ -(y-x))]
    rcases le_total x (-y) with q|q
    · rw [min_eq_left q,abs_of_nonpos (by linarith : x+y≤0)];ring
    · rw [min_eq_right q,abs_of_nonneg (by linarith : 0≤x+y)];ring
  · rw [abs_of_nonpos h,abs_of_nonneg k,abs_of_nonneg (by linarith : 0≤y-x),
      min_eq_right (abs_le.mpr ⟨by linarith,by linarith⟩ : |x+y|≤y-x)]
    rcases le_total (-x) y with q|q
    · rw [min_eq_left q,abs_of_nonneg (by linarith : 0≤x+y)];ring
    · rw [min_eq_right q,abs_of_nonpos (by linarith : x+y≤0)];ring
  · rw [abs_of_nonpos h,abs_of_nonpos k,abs_of_nonpos (by linarith : x+y≤0),
      min_eq_left (abs_le.mpr ⟨by linarith,by linarith⟩ : |y-x|≤ -(x+y))]
    rcases le_total (-x) (-y) with q|q
    · rw [min_eq_left q,abs_of_nonpos (by linarith : y-x≤0)];ring
    · rw [min_eq_right q,abs_of_nonneg (by linarith : 0≤y-x)];ring

theorem reduced (e f : Edge) :
    mainPair e f = m1*|dt e-dt f|+m2*(|dz e-dz f|+min |dt e-dt f| |dz e-dz f|) := by
  have h : leftG e f+rightG e f=min |dt e-dt f| |dz e-dz f| := by
    unfold leftG rightG under
    rw [min_identity,show e.2-f.2-(e.1-f.1)=dt e-dt f by unfold dt;ring,
      show e.1-f.1+(e.2-f.2)=dz e-dz f by unfold dz;ring]
  have g : 2*A^2+H^2=2*m1 := by unfold A H m1;linarith [tau_eq]
  have t : 2*A*H=m2 := by unfold A H m2;linarith [tau_eq]
  unfold mainPair lenG midG
  rw [g,h,t,show 4*A*H=2*m2 by linarith]
  ring

def fee (e f : Edge) := aa*V*|dt e-dt f|+bb*V*|dz e-dz f|-mainPair e f
def mismatch (e f : Edge) := abs (|dt e-dt f| - |dz e-dz f|)
theorem fee_bound (e f : Edge) : mismatch e f/100 ≤ fee e f := by
  unfold mismatch fee
  rw [reduced]
  have e1 := weight.1
  rcases le_total |dt e-dt f| |dz e-dz f| with l|l
  · rw [min_eq_left l,abs_of_nonpos (sub_nonpos.mpr l)]
    linarith only [mul_le_mul_of_nonneg_right weight.2.2 (sub_nonneg.mpr l),
      show (aa*V+bb*V)*|dt e-dt f|=(m1+2*m2)*|dt e-dt f| by rw [e1]]
  · rw [min_eq_right l,abs_of_nonneg (sub_nonneg.mpr l)]
    linarith only [mul_le_mul_of_nonneg_right weight.2.1 (sub_nonneg.mpr l),
      show (aa*V+bb*V)*|dz e-dz f|=(m1+2*m2)*|dz e-dz f| by rw [e1]]
theorem aligned {e f : Edge} (h : dt e=dz e) (k : dt f=dz f) : fee e f=0 := by
  unfold fee
  rw [reduced,h,k,min_self,← add_mul,weight.1]
  ring
#print axioms reduced
#print axioms fee_bound
#print axioms constant_W
end
end LimitPath
