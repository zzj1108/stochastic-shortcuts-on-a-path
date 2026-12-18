import Quad
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace LimitPath
noncomputable section
open intervalIntegral

def onlyEdge (e : Edge) := ins base 0 e.1 e.2
def single (e : Edge) := area (onlyEdge e)
def ray (a b x y : ℝ) := max 0 (y-x-|x-a|-|b-y|)
def tip (a b x : ℝ) := max 0 (b-x-|x-a|)
def rowGain (a b x : ℝ) := (tip a b x)^2/4+(1-b)*tip a b x

theorem ray_split {a b : ℝ} (h : a≤b) (x y : ℝ) :
    base x y - onlyEdge (a,b) x y = ray a b x y+ray (1-b) (1-a) (1-x) (1-y) := by
  unfold ray onlyEdge ins base
  simp only [add_zero]
  rw [show 1-y-(1-x)=x-y by ring,show 1-x-(1-b)=b-x by ring,
    show 1-a-(1-y)=y-a by ring,abs_sub_comm b x,abs_sub_comm y a]
  rcases le_total x y with t|t
  · rw [abs_of_nonpos (sub_nonpos.mpr t), max_eq_left
      (show x-y-|x-b|-|a-y|≤0 by linarith [abs_nonneg (x-b),abs_nonneg (a-y)]),
      add_zero]
    have r : y-x≤|x-b|+|a-y| := by linarith [neg_le_abs (x-b),neg_le_abs (a-y)]
    rw [← min_assoc,min_eq_left ((min_le_left _ _).trans (by linarith : -(x-y)≤|x-b|+|a-y|))]
    rcases le_total (-(x-y)) (|x-a|+|b-y|) with m|m
    · rw [min_eq_left m,max_eq_left (by linarith : y-x-|x-a|-|b-y|≤0)];ring
    · rw [min_eq_right m,max_eq_right (by linarith : 0≤y-x-|x-a|-|b-y|)];ring
  · rw [abs_of_nonneg (sub_nonneg.mpr t),max_eq_left
      (show y-x-|x-a|-|b-y|≤0 by linarith [abs_nonneg (x-a),abs_nonneg (b-y)]),zero_add]
    have r : x-y≤|x-a|+|b-y| := by linarith [le_abs_self (x-a),le_abs_self (b-y)]
    rw [← min_assoc,min_eq_left r]
    rcases le_total (x-y) (|x-b|+|a-y|) with m|m
    · rw [min_eq_left m,max_eq_left (by linarith : x-y-|x-b|-|a-y|≤0)];ring
    · rw [min_eq_right m,max_eq_right (by linarith : 0≤x-y-|x-b|-|a-y|)];ring

theorem split3 (f : ℝ→ℝ) (h : Continuous f) (a b : ℝ) :
    unit f = (∫ x in (0:ℝ)..a, f x) + (∫ x in a..b, f x) + (∫ x in b..1, f x) := by
  rw [integral_add_adjacent_intervals (h.intervalIntegrable _ _) (h.intervalIntegrable _ _),
    integral_add_adjacent_intervals (h.intervalIntegrable _ _) (h.intervalIntegrable _ _)]
  rfl

theorem on_segment {f g : ℝ→ℝ} {a b : ℝ} (h : a≤b) (t : ∀ x, a≤x → x≤b → f x=g x) :
    (∫ x in a..b, f x) = ∫ x in a..b, g x := by
  apply integral_congr
  rw [Set.uIcc_of_le h]
  exact fun x hx=>t x hx.1 hx.2

theorem ray_cont (a b x : ℝ) : Continuous (ray a b x) := by unfold ray;fun_prop
theorem row_cont (a b : ℝ) : Continuous (rowGain a b) := by unfold rowGain tip;fun_prop

theorem ray_integral {a b : ℝ} (ha : 0≤a) (hab : a≤b) (hb : b≤1) (x : ℝ) :
    unit (ray a b x) = rowGain a b x := by
  let h := tip a b x
  let l := b-h/2
  have H : 0≤h := le_max_left _ _
  have A : 0≤l := by
    have e : h≤b-a := max_le (by linarith) (by linarith [neg_le_abs (x-a)])
    unfold l;linarith
  have L : l≤b := by unfold l;linarith
  have f : (∫ y in (0:ℝ)..l, ray a b x y) = ∫ _y in (0:ℝ)..l, (0:ℝ) := by
    apply on_segment A
    intro y _ hy
    unfold ray
    rw [abs_of_nonneg (by linarith : 0≤b-y)]
    have e : b-x-|x-a|≤h := le_max_right _ _
    unfold l at hy
    exact max_eq_left (by linarith)
  have g : (∫ y in l..b, ray a b x y) = ∫ y in l..b, 2*y+(h-2*b) := by
    apply on_segment L
    intro y hy hy'
    unfold ray
    rw [abs_of_nonneg (by linarith : 0≤b-y)]
    unfold l at hy
    rcases max_choice 0 (b-x-|x-a|) with z|z
    · have e : h=0 := z
      have q : b-x-|x-a|≤h := le_max_right _ _
      rw [max_eq_left (by linarith : y-x-|x-a|-(b-y)≤0)]
      linarith
    · have e : h=b-x-|x-a| := z
      rw [max_eq_right (by linarith : 0≤y-x-|x-a|-(b-y))]
      linarith
  have k : (∫ y in b..1, ray a b x y) = ∫ _y in b..1, h := by
    apply on_segment hb
    intro y hy _
    unfold ray
    rw [abs_of_nonpos (by linarith : b-y≤0),show y-x-|x-a|- -(b-y)=b-x-|x-a| by ring]
    rfl
  rw [split3 _ (ray_cont a b x) l b,f,g,k,integral_const,
    integral_add (f:=fun y:ℝ=>2*y) ((continuous_const.mul continuous_id).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),integral_const_mul,integral_id,integral_const,integral_const]
  simp only [smul_eq_mul]
  change _ = h^2/4+(1-b)*h
  unfold l
  ring
end
end LimitPath
