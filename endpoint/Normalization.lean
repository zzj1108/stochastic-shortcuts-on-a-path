import ScaleAnalysis
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Filter Topology
noncomputable section
namespace Shortcuts.Spectrum

/-- An exact rearrangement. It uses no division by a loss or a bonus. -/
theorem normalize {z w t d j : ℝ} (hw : 0<w) (ht : 0<t)
    (hd : 8*d=t*t-1) (hj : 4*j=(t*w+1)*(t*(z-w))) :
    scaledRate z w t = w^2 * (d / (d+j)) := by
  have a : 1 - t⁻¹^2 = (8*d)/(t^2) := by
    rw [hd]
    field_simp
    ring
  have b : 2 * (1 + t⁻¹*w⁻¹) * (z/w-1) = (8*j)/(t^2*w^2) := by
    rw [show 8*j = 2*(4*j) by ring, hj]
    field_simp
    ring
  unfold scaledRate
  rw [a,b, show 8*d/t^2*w⁻¹^2 + 8*j/(t^2*w^2) =
          8*(d+j)/(t^2*w^2) by field_simp; ring]
  by_cases h : d+j=0
  · simp [h]
  field_simp
  ring

theorem size_limit {z w t : ℕ → ℝ} {β c : ℝ} (hb : 0<β)
    (pw : ∀ i, 0 < w i)
    (hw : Tendsto w atTop atTop)
    (hz : Tendsto (fun i => z i/w i) atTop (𝓝 (Real.sqrt 2)))
    (hr : Tendsto (fun i => t i / w i ^ β) atTop (𝓝 c)) :
    Tendsto (fun i => (t i * (z i+w i)+2) / w i ^ (1+β)) atTop
      (𝓝 (c*(Real.sqrt 2+1))) := by
  have lim : Tendsto (fun i => (2:ℝ)/w i ^ (1+β)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by linarith : 0<1+β)).comp hw)
  have h := (hr.mul (hz.add_const 1)).add lim
  rw [add_zero] at h
  refine h.congr' (Eventually.of_forall fun i => ?_)
  have u := pw i
  simp only [Real.rpow_add u,Real.rpow_one]
  field_simp
  ring

theorem size_pow {n w : ℝ} (hn : 0<n) (hw : 0<w) (α β : ℝ) (he : (1+β)*α=2) :
    (n / w ^ (1+β)) ^ α = (n ^ α) / w ^ 2 := by
  rw [Real.div_rpow hn.le (by positivity),← Real.rpow_mul hw.le,he,Real.rpow_two]

/-- Choice of the scaling coefficient for a prescribed limit. -/
def coefficient (α C : ℝ) : ℝ :=
  (2 * (Real.sqrt 2 - 1) * C) ^ α⁻¹ / (Real.sqrt 2 + 1)

theorem coefficient_pos {α C : ℝ} (hc : 0<C) : 0 < coefficient α C := by
  have h := factor_pos
  unfold coefficient
  positivity

theorem coefficient_eq {α C : ℝ} (ha : 0<α) (hc : 0<C) :
    (coefficient α C*(Real.sqrt 2+1)) ^ α * (1/(2*(Real.sqrt 2-1))) = C := by
  have h := factor_pos
  unfold coefficient
  rw [div_mul_cancel₀ _ (by positivity), Real.rpow_inv_rpow (by positivity) ha.ne']
  field_simp

theorem real_limit {z w t : ℕ → ℝ} {α β C : ℝ} (ha : 0 < α) (hb : 0 < β)
    (hc : 0<C) (he : (1+β)*α=2)
    (pw : ∀ i, 0 < w i) (pz : ∀ i, 0 ≤ z i) (pt : ∀ i, 0 < t i)
    (hw : Tendsto w atTop atTop) (ht : Tendsto t atTop atTop)
    (hz : Tendsto (fun i => z i/w i) atTop (𝓝 (Real.sqrt 2)))
    (hr : Tendsto (fun i => t i / w i ^ β) atTop (𝓝 (coefficient α C))) :
    Tendsto (fun i => ((t i*(z i+w i)+2)^α / w i ^ 2) *
      scaledRate (z i) (w i) (t i)) atTop (𝓝 C) := by
  have hn := size_limit hb pw hw hz hr
  have h := (hn.rpow_const (Or.inr ha.le)).mul (scale_limit hw ht hz)
  rw [coefficient_eq ha hc] at h
  refine h.congr' (Eventually.of_forall fun i => ?_)
  have := pt i
  have := pz i
  have := pw i
  rw [size_pow (by positivity) (pw i) α β he]

end Shortcuts.Spectrum
