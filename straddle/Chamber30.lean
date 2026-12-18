import DiskMain
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
open Filter Topology

open Set

def Range30 (p : ℝ) := 0<p ∧ p≤1/4
def Band30 (p : ℝ) := 1/8≤p ∧ p≤1/4
def Region30 (a x y z : ℝ) :=
  18/100≤a ∧ a≤9/40 ∧ 64/100≤x ∧ x<y ∧
  76/100≤y ∧ y≤82/100 ∧ 79/100≤z ∧ z≤93/100

theorem face_min30 {a b s d : ℝ} {f : ℝ→ℝ} (i : s ∈ Icc a b)
    (w : a<b) (m : IsMinOn f (Icc a b) s) (g : HasDerivAt f d s)
    (l : s=a → d<0) (h : s=b → 0<d) : s ∈ Ioo a b ∧ d=0 := by
  have t : s ∈ Ioo a b := by
    rcases i.1.eq_or_lt with rfl|u
    · have q : b-a ∈ posTangentConeAt (Icc a b) a :=
        sub_mem_posTangentConeAt_of_segment_subset (by rw [segment_eq_Icc w.le])
      have k : 0 ≤ (b-a)*d := by
        simpa only [ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.one_apply,smul_eq_mul]
          using m.localize.hasFDerivWithinAt_nonneg g.hasDerivWithinAt q
      exact False.elim ((not_lt_of_ge k) (mul_neg_of_pos_of_neg (sub_pos.mpr w) (l rfl)))
    rcases i.2.eq_or_lt with rfl|v
    · have q : a-s ∈ posTangentConeAt (Icc a s) s :=
        sub_mem_posTangentConeAt_of_segment_subset (by rw [segment_symm,segment_eq_Icc w.le])
      have k : 0 ≤ (a-s)*d := by
        simpa only [ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.one_apply,smul_eq_mul]
          using m.localize.hasFDerivWithinAt_nonneg g.hasDerivWithinAt q
      exact False.elim ((not_lt_of_ge k) (mul_neg_of_neg_of_pos (sub_neg.mpr w) (h rfl)))
    exact ⟨u,v⟩
  exact ⟨t,(m.isLocalMin (Icc_mem_nhds t.1 t.2)).hasDerivAt_eq_zero g⟩

theorem along30 {f g h k : ℝ→ℝ} {b c d e t : ℝ} (p : ℝ)
    (w : HasDerivAt f b t) (r : HasDerivAt g c t) (l : HasDerivAt h d t) (s : HasDerivAt k e t) :
    HasDerivAt (fun i=>orderedCost p (f i) (g i) (h i) (k i))
      (ga p (f t) (g t) (h t) (k t)*b+gx p (f t) (g t) (h t) (k t)*c+
      gy p (f t) (g t) (h t) (k t)*d+gz p (f t) (g t) (h t) (k t)*e) t := by
  have t1:=(deriv_part w r).add ((deriv_part w l).const_mul (1-p))
  have t2:=t1.add ((deriv_part w s).const_mul ((1-p)^2))
  have t3:=t2.add ((deriv_part r l).const_mul p)
  have t4:=t3.add ((deriv_part r s).const_mul (p*(1-p)))
  convert t4.add ((deriv_part l s).const_mul p) using 1
  unfold ga gx gy gz
  ring

#print axioms face_min30
end
end LimitPath
