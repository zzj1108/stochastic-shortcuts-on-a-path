import Class34
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section
namespace Tube34
open Spread32 Split33

open Filter Topology
variable {p q : Rate} {X Y : Site}

theorem envelope (h : Tube p) (g : Tube q) (a : Canon p X) (b : Canon q Y) :
    |Split33.value q-cost (wire X) q| ≤ 97200*‖q-p‖^2 := by
  have dist : Apart q p ‖q-p‖:=by
    intro j
    simpa only [Pi.sub_apply,Real.norm_eq_abs] using norm_le_pi_norm (q-p) j
  have k:=lipschitz g h b.1 a.1 b.2 a.2 dist
  have t:=(abs_le.mp (Tube34.compare g.prob h.prob dist (data_close k.wires))).1
  rw [b.2.value_eq,abs_le]
  constructor
  · linarith only [t,a.2.2 _ b.2.1]
  · linarith only [b.2.2 _ a.2.1,sq_nonneg ‖q-p‖]


def Interior (p : Rate) := ∃ r : ℝ, prob16 r ∧ ∀ i, |p i-r|<radius
theorem Interior.tube (k : Interior p) : Tube p := by
  obtain ⟨r,g,e⟩:=k
  exact ⟨r,g,fun i=>(e i).le⟩
theorem Interior.perm (k : Interior p) (σ : Label18) : Interior (p ∘ σ) := by
  obtain ⟨r,g,e⟩:=k
  exact ⟨r,g,fun i=>e (σ i)⟩
theorem stable (k : Interior p) (h : Split33.Strict p) : ∀ᶠ q in 𝓝 p, Tube q ∧ Split33.Sorted q := by
  obtain ⟨r,g,e⟩:=k
  have a : ∀ᶠ q : Rate in 𝓝 p, ∀ i, |q i-r|<radius := by
    apply eventually_all.mpr
    intro i
    exact (isOpen_lt (by fun_prop : Continuous fun q : Rate => |q i-r|) continuous_const).eventually_mem (e i)
  have b : ∀ᶠ q in 𝓝 p, q 0 < q 2 := (isOpen_lt (continuous_apply 0) (continuous_apply 2)).eventually_mem h.1
  have c : ∀ᶠ q in 𝓝 p, q 2 < q 1 := (isOpen_lt (continuous_apply 2) (continuous_apply 1)).eventually_mem h.2
  filter_upwards [a,b,c] with q i j l
  exact ⟨⟨r,g,fun z=>(i z).le⟩,j.le,l.le⟩

theorem derivative (k : Interior p) (h : Split33.Strict p) (a : Canon p X) :
    HasFDerivAt Split33.value (fderiv ℝ (cost (wire X)) p) p := by
  let f := fun q => Split33.value q-cost (wire X) q
  have fp : f p=0 := sub_eq_zero.mpr a.2.value_eq
  have z : HasFDerivAt f (0 : Rate →L[ℝ] ℝ) p := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
    intro c hc
    have n : ∀ᶠ x : Rate in 𝓝 0, Tube (p+x) ∧ Split33.Sorted (p+x) := by
      have t : Tendsto (fun x : Rate=>p+x) (𝓝 0) (𝓝 p) := by
        simpa using (show Continuous (fun x : Rate=>p+x) by fun_prop).continuousAt (x:=0)
          |>.tendsto
      exact t.eventually (stable k h)
    filter_upwards [n,Metric.ball_mem_nhds (0:Rate) (show 0<c/97200 by positivity)] with x hx hxb
    obtain ⟨Y,b,_⟩:=canon_unique hx.1 hx.2
    have m:=envelope k.tube hx.1 a b
    simp only [ContinuousLinearMap.zero_apply,fp,sub_zero,Real.norm_eq_abs]
    rw [Metric.mem_ball,dist_zero_right] at hxb
    rw [add_sub_cancel_left] at m
    exact m.trans (by linarith only [mul_le_mul_of_nonneg_right hxb.le (norm_nonneg x)])
  have e : Split33.value = fun q=>f q+cost (wire X) q := by funext q; unfold f;ring
  have t:=z.add (smooth (wire X) p).hasFDerivAt
  rw [zero_add] at t
  rw [e]
  exact t

#print axioms envelope
#print axioms derivative

end Tube34
end
end LimitPath
