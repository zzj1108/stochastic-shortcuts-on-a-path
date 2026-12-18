import JointMain
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
open intervalIntegral
variable {b l : ℝ}
def cap (b l x : ℝ) := min l (max 0 (b-x))
def overlap (b l x y : ℝ) := 2*min (cap b l x) (cap b l (1-y))
def slab (b l x : ℝ) := 2*b*cap b l x-(cap b l x)^2
def charge (b l : ℝ) := (b-l)*(2*b*l-l^2)+b*l^2-l^3/3
theorem cap_nn (h : 0≤l) (b x : ℝ) : 0≤cap b l x := le_min h (le_max_left ..)
theorem cap_le (b l x : ℝ) : cap b l x≤l := min_le_left ..
theorem slab_cont (b l : ℝ) : Continuous (slab b l) := by unfold slab cap;fun_prop
theorem lap_cont (b l x : ℝ) : Continuous (overlap b l x) := by unfold overlap cap;fun_prop

theorem cap_area (hl : 0≤l) (k : l≤b) (t : b≤1) (x : ℝ) :
    unit (overlap b l x)=slab b l x := by
  let m:=cap b l x
  have v:0≤m:=cap_nn hl _ _
  have u:m≤l:=cap_le .. 
  let F : ℝ→ℝ:=fun y=>2*min m (cap b l y)
  have g : Continuous F := by unfold F cap;fun_prop
  have a : (∫ y in (0:ℝ)..b-m,F y)=∫ _y in (0:ℝ)..b-m, 2*m := by
    apply on_segment (by linarith)
    intro y _ hy
    exact congrArg (fun s:ℝ=>2*s) (min_eq_left (le_min u
      (le_max_of_le_right (by linarith : m≤b-y))) : min m (cap b l y)=m)
  have c : (∫ y in b-m..b,F y)=∫ y in b-m..b, (-2)*y+2*b := by
    apply on_segment (by linarith)
    intro y hy hz
    unfold F cap
    rw [max_eq_right (sub_nonneg.mpr hz),min_eq_right (by linarith : b-y≤l),
      min_eq_right (by linarith : b-y≤m)];ring
  have d : (∫ y in b..1,F y)=∫ _y in b..1,(0:ℝ) := by
    apply on_segment t
    intro y hy _
    unfold F cap
    rw [max_eq_left (sub_nonpos.mpr hy),min_eq_right hl,min_eq_right v,mul_zero]
  change unit (fun y=>F (1-y))=2*b*m-m^2
  rw [reflect,split3 F g (b-m) b,a,c,d]
  change iv 0 (b-m) (fun _=>2*m)+iv (b-m) b (fun y=>(-2)*y+2*b)+iv b 1 (fun _=>0)=_
  rw [iv_const,affine_iv,iv_const];ring

theorem slab_area (hl : 0≤l) (k : l≤b) (t : b≤1) : unit (slab b l)=charge b l := by
  have a : (∫ x in (0:ℝ)..b-l,slab b l x)=∫ _x in (0:ℝ)..b-l,2*b*l-l^2 := by
    apply on_segment (by linarith)
    intro x _ hx
    unfold slab cap
    rw [min_eq_left (le_max_of_le_right (by linarith : l≤b-x))]
  have c : (∫ x in b-l..b,slab b l x)=∫ x in b-l..b,2*b*(b-x)-(b-x)^2 := by
    apply on_segment (by linarith)
    intro x hx hy
    unfold slab cap
    rw [max_eq_right (sub_nonneg.mpr hy),min_eq_right (by linarith : b-x≤l)]
  have d : (∫ x in b..1,slab b l x)=∫ _x in b..1,(0:ℝ) := by
    apply on_segment t
    intro x hx _
    unfold slab cap
    rw [max_eq_left (sub_nonpos.mpr hx),min_eq_right hl];ring
  rw [split3 _ (slab_cont b l) (b-l) b,a,c,d,integral_const,
    integral_sub (f:=fun x:ℝ=>2*b*(b-x)) (g:=fun x:ℝ=>(b-x)^2)
      (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_const_mul,integral_comp_sub_left (fun x:ℝ=>x) b,
    integral_comp_sub_left (fun x:ℝ=>x^2) b,integral_id,integral_pow,integral_const]
  simp only [smul_eq_mul]
  unfold charge
  norm_num
  ring
#print axioms cap_area
#print axioms slab_area
end
end LimitPath
