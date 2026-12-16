import HubMain
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
open intervalIntegral
variable {b m l r : ℝ}

def wedge (b m t : ℝ) := max 0 (min (t-b) (m-t))
theorem wedge_range (h : b≤m) (t : ℝ) : 0≤wedge b m t ∧ wedge b m t≤(m-b)/2 := by
  refine ⟨le_max_left ..,max_le (by linarith) ?_⟩
  linarith only [min_le_left (t-b) (m-t),min_le_right (t-b) (m-t)]

theorem folded {f : ℝ→ℝ} (c : Continuous f) (z : f 0=0) (a : 0≤b) (h : b≤m) (d : m≤1) :
    unit (fun x=>f (wedge b m x)) = 2*(∫ x in (0:ℝ)..(m-b)/2, f x) := by
  let F:=fun x=>f (wedge b m x)
  have k : Continuous F:=by unfold F wedge;fun_prop
  have e : (∫ x in (0:ℝ)..b,F x)=∫ _x in (0:ℝ)..b,(0:ℝ) := by
    apply on_segment a
    intro x _ hx
    unfold F wedge
    rw [max_eq_left ((min_le_left ..).trans (sub_nonpos.mpr hx)),z]
  have g : (∫ x in m..1,F x)=∫ _x in m..1,(0:ℝ) := by
    apply on_segment d
    intro x hx _
    unfold F wedge
    rw [max_eq_left ((min_le_right ..).trans (sub_nonpos.mpr hx)),z]
  have i : (∫ x in b..(b+m)/2,F x)=∫ x in b..(b+m)/2,f (x-b) := by
    apply on_segment (by linarith)
    intro x u v
    unfold F wedge
    rw [min_eq_left (by linarith : x-b≤m-x),max_eq_right (sub_nonneg.mpr u)]
  have j : (∫ x in ((b+m)/2)..m,F x)=∫ x in ((b+m)/2)..m,f (m-x) := by
    apply on_segment (by linarith)
    intro x u v
    unfold F wedge
    rw [min_eq_right (by linarith : m-x≤x-b),max_eq_right (sub_nonneg.mpr v)]
  rw [split3 F k b m,e,g,← integral_add_adjacent_intervals (k.intervalIntegrable b ((b+m)/2))
    (k.intervalIntegrable _ m),i,j,integral_comp_sub_right f b,integral_comp_sub_left f m,
    sub_self,sub_self,show (b+m)/2-b=(m-b)/2 by ring,show m-(b+m)/2=(m-b)/2 by ring]
  simp only [integral_const,smul_eq_mul];ring

def peak (b m x y : ℝ) := 2*min (wedge b m x) (wedge b m (1-y))
def ribbon (b m x : ℝ) := 2*(m-b)*wedge b m x-2*(wedge b m x)^2

theorem peak_row (a : 0≤b) (h : b≤m) (d : m≤1) (x : ℝ) :
    unit (peak b m x)=ribbon b m x := by
  let r:=wedge b m x
  obtain ⟨i,j⟩:=wedge_range h x
  let f:=fun t:ℝ=>2*min r t
  have c : Continuous f:=by unfold f;fun_prop
  have o : f 0=0:=by unfold f r;rw [min_eq_right i,mul_zero]
  have g : (∫ t in (0:ℝ)..r,f t)=∫ t in (0:ℝ)..r,2*t := by
    apply on_segment i;intro t _ ht;unfold f;rw [min_eq_right ht]
  have k : (∫ t in r..(m-b)/2,f t)=∫ _t in r..(m-b)/2,2*r := by
    apply on_segment j;intro t ht _;unfold f;rw [min_eq_left ht]
  change unit (fun y=>f (wedge b m (1-y)))=2*(m-b)*r-2*r^2
  rw [reflect (fun y=>f (wedge b m y)),folded c o a h d,
    ← integral_add_adjacent_intervals (c.intervalIntegrable 0 r) (c.intervalIntegrable _ _),
    g,k,integral_const_mul,integral_id,integral_const,smul_eq_mul]
  ring

theorem ribbon_area (a : 0≤b) (h : b≤m) (d : m≤1) : unit (ribbon b m)=(m-b)^3/3 := by
  let f:=fun t:ℝ=>2*(m-b)*t-2*t^2
  rw [show ribbon b m=(fun t=>f (wedge b m t)) from rfl,
    folded (f:=f) (by unfold f;fun_prop) (by unfold f;ring) a h d]
  unfold f
  rw [integral_sub (f:=fun t:ℝ=>2*(m-b)*t) (g:=fun t:ℝ=>2*t^2)
      (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_const_mul,integral_const_mul,integral_id,integral_pow]
  norm_num
  ring
#print axioms peak_row
#print axioms ribbon_area
end
end LimitPath
