import Reduction
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
namespace Packed
open Finset

noncomputable section

/-- The same profile wins twice, with a strict loss in between. -/
theorem return_test {a b : P} {x y z : ℝ} (hx : 0<x) (h : x<y) (k : y<z)
    (l : val b x ≤ val a x) (m : val a y < val b y) (r : val b z ≤ val a z) :
    b.s<a.s ∧ a.t<b.t ∧ b.u<a.u ∧
    4*((a.s:ℝ)-b.s)*(a.u-(b.u:ℝ)) < ((b.t:ℝ)-a.t)^2 := by
  let c : ℝ := (a.s:ℝ)-b.s
  let d : ℝ := (a.t:ℝ)-b.t
  let e : ℝ := (a.u:ℝ)-b.u
  have id (v : ℝ) : val a v-val b v=c+d*v+e*v^2 := by unfold val c d e;ring
  have lo := sub_nonneg.mpr l
  have mid := sub_neg.mpr m
  have hi := sub_nonneg.mpr r
  rw [id] at lo mid hi
  obtain ⟨hc,he⟩ := coefficients hx h k lo mid hi
  have hd : d < 0 := by
    by_contra! hd
    nlinarith only [hc,mid,mul_nonneg hd (hx.trans h).le,mul_nonneg he.le (sq_nonneg y)]
  have disc : 4*c*e < (-d)^2 := by
    nlinarith only [mul_neg_of_pos_of_neg he mid,sq_nonneg (d+2*e*y)]
  rw [show -d=(b.t:ℝ)-a.t by unfold d;ring] at disc
  exact ⟨by exact_mod_cast sub_pos.mp hc,by exact_mod_cast sub_neg.mp hd,
    by exact_mod_cast sub_pos.mp he,disc⟩

/-- For any feasible family of affine objectives a winner at x and z wins in between. -/
theorem affine_interval {ι : Type} (s t : ι → ℝ) (a : ι) {x y z : ℝ}
    (h : x<y) (k : y<z)
    (l : ∀ b, s b+t b*x ≤ s a+t a*x) (r : ∀ b, s b+t b*z ≤ s a+t a*z) :
    ∀ b, s b+t b*y ≤ s a+t a*y := by
  intro b
  rcases le_total (t b) (t a) with w|w
  · nlinarith only [l b,mul_nonneg (sub_nonneg.mpr w) (sub_nonneg.mpr h.le)]
  · nlinarith only [r b,mul_nonneg (sub_nonneg.mpr w) (sub_nonneg.mpr k.le)]

theorem two_factor (s t p : ℝ) (hp : p<1) :
    p*(1-p)*s+p^2*t = p*(1-p)*(s+t*odds p) := by
  have ne : 1-p ≠ 0 := by linarith
  unfold odds;field_simp;ring

#print axioms return_test
#print axioms affine_interval
#print axioms two_factor
end
end Packed
