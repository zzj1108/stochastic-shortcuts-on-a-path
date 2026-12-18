import Orbit29
import Bridge29
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
open Filter Topology

variable {p : ℝ}

def realBranch29 (p : ℝ) := extract29 (branch29 p)

theorem coe_norm29 (h : 0 ≤ p) : ‖(p:ℂ)‖=p := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h]

theorem orbit_bridge29 (n : ℕ) (p : ℝ) :
    orbit29 n p = embed29 (iterate28 n p) := by
  induction n with
  | zero => simp [orbit29,iterate28,embed29]
  | succ n e => rw [orbit_step29,e,bridge29,iterate28_succ]

theorem orbit_limit29 {q : ℂ} (h : ‖q‖≤251/2000) :
    Tendsto (fun n => orbit29 n q) atTop (𝓝 (branch29 q)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _=>norm_nonneg _) (orbit_error29 h) ?_
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0≤31/4*‖q‖ by positivity)
      (by linarith)).const_mul (4:ℝ)

theorem real_spec29 (h : 0≤p) (e : p≤1/8) :
    embed29 (realBranch29 p) = branch29 p := by
  have l := orbit_limit29 (q:=(p:ℂ)) ((coe_norm29 h).le.trans (e.trans (by norm_num : (1/8:ℝ)≤251/2000)))
  have c : Continuous (fun w=>embed29 (extract29 w)) := by unfold embed29 extract29; fun_prop
  apply tendsto_nhds_unique _ l
  apply (c.continuousAt.tendsto.comp l).congr'
  filter_upwards with n
  simp only [Function.comp_apply,orbit_bridge29,real_left29]

theorem real_fixed29 (h : 0≤p) (e : p≤1/8) : map28 p (realBranch29 p) = realBranch29 p := by
  have f:= (disk_spec29 (p:=(p:ℂ)) ((coe_norm29 h).le.trans (e.trans (by norm_num : (1/8:ℝ)≤251/2000)))).2
  rw [← real_spec29 h e,bridge29] at f
  simpa only [real_left29] using congrArg extract29 f

theorem real_error29 (h : 0≤p) (e : p≤1/8) (n : ℕ) :
    ‖iterate28 n p-realBranch29 p‖ ≤ 4*(31/4*p)^n := by
  have b:=orbit_error29 (p:=(p:ℂ)) ((coe_norm29 h).le.trans (e.trans (by norm_num : (1/8:ℝ)≤251/2000))) n
  rw [coe_norm29 h,orbit_bridge29,←real_spec29 h e,←embed_sub29,norm_embed29] at b
  exact b

theorem real_box29 (h : 0≤p) (e : p≤1/8) :
    |(realBranch29 p).1|≤1 ∧ |(realBranch29 p).2.1|≤2 ∧
    |(realBranch29 p).2.2.1|≤1 ∧ |(realBranch29 p).2.2.2|≤4 := by
  have b:=(disk_spec29 (p:=(p:ℂ)) ((coe_norm29 h).le.trans (e.trans (by norm_num : (1/8:ℝ)≤251/2000)))).1
  rw [←real_spec29 h e] at b
  simpa only [Box29,embed29,Complex.norm_real,Real.norm_eq_abs] using b

theorem real_close29 (h : 0≤p) (e : p≤1/8) :
    |(realBranch29 p).1-ca|≤9/2*p ∧ |(realBranch29 p).2.1-cx|≤41/4*p ∧
    |(realBranch29 p).2.2.1-cy|≤13/2*p ∧ |(realBranch29 p).2.2.2-cz|≤37/2*p := by
  have hp := (coe_norm29 h).le.trans (e.trans (by norm_num : (1/8:ℝ)≤251/2000))
  obtain ⟨u,w⟩:=disk_spec29 hp
  rw [←real_spec29 h e] at u w
  have t {x c m : ℝ} {z : ℂ} (q : (c:ℂ) + p*z = (x:ℂ)) (j : ‖z‖≤m) : |x-c|≤m*p := by
    rw [←Real.norm_eq_abs,←Complex.norm_real,Complex.ofReal_sub,←q,add_sub_cancel_left,
      norm_mul,coe_norm29 h,mul_comm]
    exact mul_le_mul_of_nonneg_right j h
  simp only [diskMap29,rowA29,rowX29,rowY29,rowZ29,embed29,Prod.mk.injEq] at w
  exact ⟨t w.1 (tail_boundA29.val _ hp _ u),t w.2.1 (tail_boundX29.val _ hp _ u),
    t w.2.2.1 (tail_boundY29.val _ hp _ u),t w.2.2.2 (tail_boundZ29.val _ hp _ u)⟩

#print axioms real_fixed29
#print axioms real_error29
#print axioms real_close29
end
end LimitPath
