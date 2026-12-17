import Orbit29
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.TaylorSeries
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace LimitPath
noncomputable section
open Filter Topology

open Metric
open scoped NNReal ENNReal

theorem orbit_entire29 (n : ℕ) : Differentiable ℂ (orbit29 n) := by
  induction n with
  | zero => exact differentiable_const _
  | succ n h => exact disk_diff29 _ h

theorem uniform29 : TendstoUniformlyOn orbit29 branch29 atTop (closedBall 0 (251/2000)) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε he
  have t : Tendsto (fun n : ℕ => 4*(7781/8000:ℝ)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ)≤7781/8000 by norm_num)
        (by norm_num)).const_mul (4:ℝ)
  filter_upwards [t.eventually_lt_const he] with n hn
  intro p hp
  rw [mem_closedBall_zero_iff] at hp
  rw [dist_comm,dist_eq_norm]
  refine lt_of_le_of_lt ((orbit_error29 hp n).trans ?_) hn
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) n) (by norm_num)

theorem regular29 : DiffContOnCl ℂ branch29 (ball 0 (251/2000)) := by
  constructor
  · exact (uniform29.mono ball_subset_closedBall).tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun n=>(orbit_entire29 n).differentiableOn) isOpen_ball
  · rw [closure_ball _ (by norm_num : (251/2000:ℝ)≠0)]
    exact uniform29.continuousOn (Eventually.of_forall fun n=>(orbit_entire29 n).continuous.continuousOn)

theorem taylor29 {p : ℂ} (hp : ‖p‖ < 251/2000) :
    HasSum (fun n => ((n.factorial:ℂ)⁻¹) • p^n • iteratedDeriv n branch29 0) (branch29 p) := by
  simpa only [sub_zero] using Complex.hasSum_taylorSeries_on_ball regular29.differentiableOn
    (mem_ball_zero_iff.mpr hp)

def diskSeries29 := cauchyPowerSeries branch29 0 (251/2000)

theorem series29 {p : ℂ} (hp : ‖p‖ < 251/2000) :
    HasSum (fun n => p^n • diskSeries29.coeff n) (branch29 p) := by
  let r : ℝ≥0 := ⟨251/2000,by norm_num⟩
  have e : HasFPowerSeriesOnBall branch29 diskSeries29 0 (r:ℝ≥0∞) :=
    DiffContOnCl.hasFPowerSeriesOnBall (R:=r) regular29 (by change (0:ℝ)<251/2000; norm_num)
  have w : p ∈ EMetric.ball (0:ℂ) (r:ℝ≥0∞) := by
    rw [Metric.emetric_ball_nnreal]
    exact mem_ball_zero_iff.mpr hp
  simpa only [sub_zero,FormalMultilinearSeries.apply_eq_prod_smul_coeff,Fin.prod_const] using e.hasSum_sub w

theorem coeff_bound29 (n : ℕ) : ‖diskSeries29.coeff n‖ ≤ 4*(2000/251)^n := by
  rw [FormalMultilinearSeries.coeff,diskSeries29,show (1:Fin n→ℂ)=(fun _=>(1:ℂ)) from rfl]
  rw [cauchyPowerSeries_apply]
  refine (circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
    (C:=(2000/251)^n*((2000/251)*4)) (by norm_num) ?_).trans (by exact le_of_eq (by ring))
  intro z hz
  rw [mem_sphere_zero_iff_norm] at hz
  rw [sub_zero,one_div,norm_smul,norm_smul,norm_pow,norm_inv,hz]
  rw [show (251/2000:ℝ)⁻¹=2000/251 by norm_num]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (box_norm29 (disk_spec29 hz.le).1)
    (by norm_num)) (by positivity)

#print axioms uniform29
#print axioms regular29
#print axioms taylor29
#print axioms series29
#print axioms coeff_bound29
end
end LimitPath

