import Class33
import Mathlib.Analysis.Calculus.LocalExtr.Basic
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section
namespace Split33
open Spread32

open Filter Topology
variable {u : Trio} {p q : Rate} {X Y : Site}

def value (p : Rate) := cost (winner p).choose p
theorem value_le (p : Rate) (h : u∈box 3) : value p≤cost u p :=
  (winner p).choose_spec.2 u h
theorem Win.value_eq (h : Win u p) : value p=cost u p :=
  le_antisymm (value_le _ h.1) (h.2 _ (winner p).choose_spec.1)
theorem value_perm (p : Rate) (σ : Label18) : value (p ∘ σ)=value p := by
  obtain ⟨u,w⟩:=winner p
  rw [w.value_eq,(w.perm σ).value_eq,perm_cost]

theorem perm_diff (p : Rate) (σ : Label18) : DifferentiableAt ℝ (fun q : Rate=>q ∘ σ) p := by
  apply differentiableAt_pi.mpr
  intro i
  exact (differentiable_apply (σ i)).differentiableAt

theorem diff_perm (p : Rate) (σ : Label18) (d : DifferentiableAt ℝ value (p ∘ σ)) :
    DifferentiableAt ℝ value p := by
  have h:=d.comp p (perm_diff p σ)
  have e : value ∘ (fun q : Rate=>q ∘ σ) = value:=funext (fun _=>value_perm _ _)
  rw [e] at h
  exact h

theorem smooth (u : Trio) (p : Rate) : DifferentiableAt ℝ (cost u) p := by
  change DifferentiableAt ℝ (fun p : Rate=>cost u p) p
  unfold cost expected bill
  fun_prop

theorem envelope (h : Local p) (g : Local q) (a : Canon p X) (b : Canon q Y) :
    |value q-cost (wire X) q| ≤ 64800*‖q-p‖^2 := by
  have dist : Apart q p ‖q-p‖:=by
    intro j
    simpa only [Pi.sub_apply,Real.norm_eq_abs] using norm_le_pi_norm (q-p) j
  have k:=lipschitz g h b.1 a.1 b.2 a.2 dist
  have t:=(abs_le.mp (rate_bound g h dist (data_close k.wires))).1
  rw [b.2.value_eq,abs_le]
  constructor
  · linarith only [t,a.2.2 _ b.2.1]
  · linarith only [b.2.2 _ a.2.1,sq_nonneg ‖q-p‖]

def Inside (p : Rate) := ∀ i, |p i-1/4|<eps
def Strict (p : Rate) := p 0<p 2 ∧ p 2<p 1
theorem Inside.local' (k : Inside p) : Local p := fun i=>(k i).le
theorem Inside.perm (k : Inside p) (σ : Label18) : Inside (p ∘ σ) := fun i=>k (σ i)
theorem stable (k : Inside p) (h : Strict p) : ∀ᶠ q in 𝓝 p, Local q ∧ Sorted q := by
  have a : ∀ᶠ q in 𝓝 p, Inside q := by
    unfold Inside
    apply eventually_all.mpr
    intro i
    exact (isOpen_lt (by fun_prop : Continuous fun q : Rate => |q i-1/4|) continuous_const).eventually_mem (k i)
  have b : ∀ᶠ q in 𝓝 p, q 0 < q 2 := (isOpen_lt (continuous_apply 0) (continuous_apply 2)).eventually_mem h.1
  have c : ∀ᶠ q in 𝓝 p, q 2 < q 1 := (isOpen_lt (continuous_apply 2) (continuous_apply 1)).eventually_mem h.2
  filter_upwards [a,b,c] with q i j l
  exact ⟨i.local',j.le,l.le⟩

theorem derivative (k : Inside p) (h : Strict p) (a : Canon p X) :
    HasFDerivAt value (fderiv ℝ (cost (wire X)) p) p := by
  let f := fun q => value q-cost (wire X) q
  have fp : f p=0 := sub_eq_zero.mpr a.2.value_eq
  have z : HasFDerivAt f (0 : Rate →L[ℝ] ℝ) p := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
    intro c hc
    have n : ∀ᶠ x : Rate in 𝓝 0, Local (p+x) ∧ Sorted (p+x) := by
      have t : Tendsto (fun x : Rate=>p+x) (𝓝 0) (𝓝 p) := by
        simpa using (show Continuous (fun x : Rate=>p+x) by fun_prop).continuousAt (x:=0)
          |>.tendsto
      exact t.eventually (stable k h)
    filter_upwards [n,Metric.ball_mem_nhds (0:Rate) (show 0<c/64800 by positivity)] with x hx hxb
    obtain ⟨Y,b,_⟩:=canon_unique hx.1 hx.2
    have m:=envelope k.local' hx.1 a b
    simp only [ContinuousLinearMap.zero_apply,fp,sub_zero,Real.norm_eq_abs]
    rw [Metric.mem_ball,dist_zero_right] at hxb
    rw [add_sub_cancel_left] at m
    exact m.trans (by linarith only [mul_le_mul_of_nonneg_right hxb.le (norm_nonneg x)])
  have e : value = fun q=>f q+cost (wire X) q := by funext q; unfold f;ring
  have t:=z.add (smooth (wire X) p).hasFDerivAt
  rw [zero_add] at t
  rw [e]
  exact t

#print axioms envelope
#print axioms derivative
end Split33
end
end LimitPath
