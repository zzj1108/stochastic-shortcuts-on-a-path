import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.Order.Floor
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Filter Topology
noncomputable section
namespace Shortcuts.Spectrum

/-- Upward odd rounding with a minimum of 3. -/
def roundOdd (x : ℝ) : ℕ := 2 * ⌊x / 2⌋₊ + 3

theorem rounding (x : ℝ) (hx : 0 ≤ x) :
    x ≤ (roundOdd x : ℝ) ∧ (roundOdd x : ℝ) ≤ x+3 := by
  unfold roundOdd
  push_cast
  have ha := Nat.floor_le (show 0 ≤ x/2 by positivity)
  have hb := Nat.lt_floor_add_one (x/2)
  constructor <;> linarith

theorem oddOK (x : ℝ) : 3 ≤ roundOdd x ∧ roundOdd x % 2 = 1 := by
  unfold roundOdd
  omega

theorem rounding_scale {w : ℕ → ℝ} (hw : Tendsto w atTop atTop)
    (pos : ∀ i, 0 < w i) {β c : ℝ} (b0 : 0 < β) (b1 : β < 1) (hc : 0 < c) :
    let t := fun i => (roundOdd (c * (w i)^β) : ℝ)
    Tendsto t atTop atTop ∧
    Tendsto (fun i => t i / (w i)^β) atTop (𝓝 c) ∧
    Tendsto (fun i => t i / w i) atTop (𝓝 0) := by
  let t := fun i => (roundOdd (c * (w i)^β) : ℝ)
  have wp : ∀ i, 0 < (w i)^β := fun i => Real.rpow_pos_of_pos (pos i) β
  have h := fun i => rounding _ (mul_nonneg hc.le (wp i).le)
  have u : Tendsto (fun i => (w i)^β) atTop atTop := (tendsto_rpow_atTop b0).comp hw
  have ut : Tendsto t atTop atTop :=
    tendsto_atTop_mono (fun i => (h i).1) (u.const_mul_atTop hc)
  have h₃ : Tendsto (fun i => (3:ℝ)/(w i)^β) atTop (𝓝 0) := tendsto_const_nhds.div_atTop u
  have r : Tendsto (fun i => t i / (w i)^β) atTop (𝓝 c) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun _ => c) (h := fun i => c+3/(w i)^β)
      tendsto_const_nhds (by simpa using h₃.const_add c) ?_ ?_
    · exact fun i => (le_div_iff₀ (wp i)).mpr (h i).1
    · intro i
      rw [div_le_iff₀ (wp i),add_mul,div_mul_cancel₀ _ (wp i).ne']
      exact (h i).2
  refine ⟨ut,r,?_⟩
  have v : Tendsto (fun i => (w i) ^ (-(1-β))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < 1-β)).comp hw
  have hzero := r.mul v
  rw [mul_zero] at hzero
  refine hzero.congr' (Eventually.of_forall fun i => ?_)
  change t i / w i ^ β * (w i)^(-(1-β)) = t i / w i
  rw [show -(1-β) = β-1 by ring,Real.rpow_sub (pos i),Real.rpow_one]
  exact div_mul_div_cancel₀ (wp i).ne'

theorem ratio_sqrt {w z : ℕ → ℝ} (hw : Tendsto w atTop atTop)
    (pw : ∀ i, 0 < w i) (pz : ∀ i, 0 ≤ z i)
    (norm : ∀ i, z i ^ 2 = 2 * w i ^ 2 - 1) :
    Tendsto (fun i => z i / w i) atTop (𝓝 (Real.sqrt 2)) := by
  have s : Tendsto (fun i => 2 - (w i)⁻¹ ^ 2) atTop (𝓝 (2 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (2:ℝ))).sub (hw.inv_tendsto_atTop.pow 2)
  refine s.sqrt.congr' (Eventually.of_forall fun i => ?_)
  have h : 2 - (w i)⁻¹ ^ 2 = (z i / w i)^2 := by
    rw [div_pow,norm i]
    have hi := pw i
    field_simp
  rw [h,Real.sqrt_sq (div_nonneg (pz i) (pw i).le)]

theorem factor_pos : 0 < Real.sqrt 2 - 1 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2), Real.sqrt_nonneg 2]

def scaledRate (z w t : ℝ) :=
  (1 - t⁻¹ ^ 2) / ((1 - t⁻¹ ^ 2) * w⁻¹ ^ 2 +
      2 * (1 + t⁻¹ * w⁻¹) * (z/w - 1))

theorem scale_limit {z w t : ℕ → ℝ} (hw : Tendsto w atTop atTop)
    (ht : Tendsto t atTop atTop)
    (hz : Tendsto (fun i => z i/w i) atTop (𝓝 (Real.sqrt 2))) :
    Tendsto (fun i => scaledRate (z i) (w i) (t i)) atTop
      (𝓝 (1 / (2 * (Real.sqrt 2 - 1)))) := by
  have u := ht.inv_tendsto_atTop
  have v := hw.inv_tendsto_atTop
  have m := (tendsto_const_nhds (x := (1:ℝ))).sub (u.pow 2)
  have q := (((u.mul v).const_add 1).const_mul 2).mul (hz.sub_const 1)
  have den := (m.mul (v.pow 2)).add q
  have hp := factor_pos
  have res := m.div den (by simp; positivity)
  simpa [scaledRate] using res

end Shortcuts.Spectrum
