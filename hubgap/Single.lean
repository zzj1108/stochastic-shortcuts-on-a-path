import Gain
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace LimitPath
noncomputable section
open intervalIntegral

theorem row_integral {a b : ℝ} (ha : 0≤a) (hab : a≤b) (hb : b≤1) :
    unit (rowGain a b) =
    a*((b-a)^2/4+(1-b)*(b-a)) + (b-a)^3/24+(1-b)*(b-a)^2/4 := by
  let m := (a+b)/2
  have h : a≤m := by unfold m;linarith
  have l : m≤1 := by unfold m;linarith
  have f : (∫ x in (0:ℝ)..a, rowGain a b x) = ∫ _x in (0:ℝ)..a, ((b-a)^2/4+(1-b)*(b-a)) := by
    apply on_segment ha
    intro x _ hx
    unfold rowGain tip
    rw [abs_of_nonpos (sub_nonpos.mpr hx),show b-x- -(x-a)=b-a by ring,
      max_eq_right (sub_nonneg.mpr hab)]
  have g : (∫ x in a..m, rowGain a b x) = ∫ x in a..m, (m-x)^2+2*(1-b)*(m-x) := by
    apply on_segment h
    intro x hx hx'
    unfold rowGain tip
    unfold m at hx' ⊢
    rw [abs_of_nonneg (sub_nonneg.mpr hx),max_eq_right (by linarith : 0≤b-x-(x-a))]
    ring
  have k : (∫ x in m..1, rowGain a b x) = ∫ _x in m..1, (0:ℝ) := by
    apply on_segment l
    intro x hx _
    unfold rowGain tip
    unfold m at hx
    rw [max_eq_left (by linarith [le_abs_self (x-a)] : b-x-|x-a|≤0)]
    ring
  rw [split3 _ (row_cont a b) a m,f,g,k,integral_const,
    integral_add (f:=fun x:ℝ=>(m-x)^2) (g:=fun x:ℝ=>2*(1-b)*(m-x))
      (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_const_mul,integral_comp_sub_left (fun x:ℝ=>x^2) m,
    integral_comp_sub_left (fun x:ℝ=>x) m,integral_pow,integral_id,integral_const]
  simp only [smul_eq_mul]
  unfold m
  norm_num
  ring

theorem edge_reg (e : Edge) : Regular (onlyEdge e) :=
  regular (fun _ : Unit=>e) [()] le_rfl
theorem line_reg : Regular base := regular (fun _ : Unit=>((0,0):Edge)) [] le_rfl

theorem reflect (f : ℝ→ℝ) : unit (fun x=>f (1-x))=unit f := by
  unfold unit
  rw [integral_comp_sub_left f 1,sub_zero,sub_self]

theorem split_area {a b : ℝ} (ha : 0≤a) (hab : a≤b) (hb : b≤1) :
    area base - single (a,b) = unit (rowGain a b) + unit (rowGain (1-b) (1-a)) := by
  have e : ∀ x, unit (base x)-unit (onlyEdge (a,b) x) =
      rowGain a b x + rowGain (1-b) (1-a) (1-x) := by
    intro x
    have t : (fun y=>base x y - onlyEdge (a,b) x y) =
        (fun y=>ray a b x y+ray (1-b) (1-a) (1-x) (1-y)) := funext (ray_split hab x)
    have j : Continuous (fun y=>ray (1-b) (1-a) (1-x) (1-y)) :=
      (ray_cont _ _ _).comp (continuous_const.sub continuous_id)
    rw [← ray_integral ha hab hb x,← ray_integral (sub_nonneg.mpr hb)
      (by linarith : 1-b≤1-a) (by linarith) (1-x),← reflect (ray (1-b) (1-a) (1-x))]
    unfold unit
    rw [← integral_sub ((line_reg.row x).cont.intervalIntegrable _ _)
      (((edge_reg (a,b)).row x).cont.intervalIntegrable _ _),t,
      integral_add ((ray_cont _ _ _).intervalIntegrable _ _) (j.intervalIntegrable _ _)]
  have t := funext e
  have h : Continuous (fun x=>rowGain (1-b) (1-a) (1-x)) :=
    (row_cont _ _).comp (continuous_const.sub continuous_id)
  rw [← reflect (rowGain (1-b) (1-a))]
  unfold single area
  change (∫ x in (0:ℝ)..1, unit (base x)) - (∫ x in (0:ℝ)..1, unit (onlyEdge (a,b) x)) =
    (∫ x in (0:ℝ)..1, rowGain a b x) + (∫ x in (0:ℝ)..1, rowGain (1-b) (1-a) (1-x))
  rw [← integral_sub (line_reg.rows.cont.intervalIntegrable _ _)
    ((edge_reg (a,b)).rows.cont.intervalIntegrable _ _),t,
    integral_add ((row_cont _ _).intervalIntegrable _ _) (h.intervalIntegrable _ _)]

def gain (t : ℝ) : ℝ := t*(1-t)/2+t^3/12
theorem single_formula {a b : ℝ} (ha : 0≤a) (hab : a≤b) (hb : b≤1) :
    single (a,b) = area base - gain (b-a) + (b-a)*(a+b-1)^2/2 := by
  have h := split_area ha hab hb
  rw [row_integral ha hab hb,row_integral (sub_nonneg.mpr hb)
    (by linarith : 1-b≤1-a) (by linarith)] at h
  unfold gain
  linarith only [h]
#print axioms single_formula
end
end LimitPath
