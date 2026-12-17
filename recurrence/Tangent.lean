import Margin
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a x y z b t : ℝ}

def rim (t : ℝ) := t^2-2*t^3/3
def innerGap (t : ℝ) := t^2/2-t^3/4
def rimD (t : ℝ) := 2*t*(1-t)
def innerD (t : ℝ) := t-3*t^2/4
def cutA := (7-Real.sqrt 34)/10
theorem cut_bounds : 1169/10000≤cutA ∧ cutA≤117/1000 := by
  unfold cutA
  have k:=Real.sq_sqrt (by norm_num : (0:ℝ)≤34)
  have l:=Real.sqrt_nonneg 34
  constructor <;> nlinarith
theorem balance_cut : innerD (gap3 cutA)=rimD cutA := by
  unfold innerD rimD gap3 cutA
  linarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤34)]

theorem rim_lower (h : t≤1) :
    rim cutA+rimD cutA*(t-cutA)≤rim t := by
  have w : 0≤1-2*(t+2*cutA)/3:=by linarith [cut_bounds]
  unfold rim rimD
  linarith only [mul_nonneg w (sq_nonneg (t-cutA))]

theorem gap_lower (h : t≤1) :
    innerGap (gap3 cutA)+rimD cutA*(t-gap3 cutA)≤ innerGap t := by
  rw [← balance_cut]
  have w : 0≤1/2-(t+2*gap3 cutA)/4:=by unfold gap3;linarith [cut_bounds]
  unfold innerGap innerD
  linarith only [mul_nonneg w (sq_nonneg (t-gap3 cutA))]

theorem line_decomp (a x y z : ℝ) : lineU a x y z=rim a+rim (1-z)-1/3+
    innerGap (x-a)+innerGap (y-x)+innerGap (z-y) := by
  unfold lineU part gain rim innerGap;ring

theorem certOne (j : Bool) (o : Ordered4 a x y z) :
    treeC 1 1 cutA≤starC j 1 1 a x y z := by
  have w : starC j 1 1 a x y z=lineU a x y z := by
    cases j <;> simp [starC,lineU]
  have k : treeC 1 1 cutA=rim cutA+rim cutA-1/3+3*innerGap (gap3 cutA) := by
    simp only [treeC,line_decomp,sub_self,zero_mul,one_mul,zero_add]
    unfold innerGap gap3 rim;ring
  rw [w,k,line_decomp]
  obtain ⟨ha,hx,hy,hz,ht⟩:=o
  have f : 2*cutA+3*gap3 cutA-1=0 := by unfold gap3;ring
  linarith only [rim_lower (show a≤1 by linarith),rim_lower (show 1-z≤1 by linarith),
    gap_lower (show x-a≤1 by linarith),gap_lower (show y-x≤1 by linarith),
    gap_lower (show z-y≤1 by linarith),show rimD cutA*(2*cutA+3*gap3 cutA-1)=0 by rw [f,mul_zero]]

theorem last_two : treeC (7/10) (7/10) cutA+marginC (7/10) (7/10)≤ -25400/100000 ∧
    treeC (7/10) 1 cutA+marginC (7/10) 1≤ -23600/100000 := by
  have h:=cut_bounds
  have r : 20*cutA^2-28*cutA+3=0 := by unfold cutA;linarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤34)]
  have g : (20*cutA^2-28*cutA+3)*cutA=0:=by rw [r,zero_mul]
  unfold marginC treeC lineS lineT lineU gap3 part gain charge
  constructor <;> linarith only [h,r,g]
#print axioms certOne
#print axioms last_two
end
end LimitPath
