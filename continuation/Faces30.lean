import Chamber30
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
open Filter Topology

variable {p a x y z : ℝ}

def d30 (s : ℝ) := s-3*s^2/4

theorem floor30 {s l h c : ℝ} (u : l≤s) (v : s≤h)
    (w : c≤d30 l) (r : c≤d30 h) : c≤d30 s := by
  rcases le_total s (2/3) with i|i
  · unfold d30 at *
    linarith only [w,mul_nonneg (sub_nonneg.mpr u) (show 0≤4-3*(s+l) by linarith)]
  · unfold d30 at *
    linarith only [r,mul_nonneg (sub_nonneg.mpr v) (show 0≤3*(s+h)-4 by linarith)]

theorem roof30 {s h c : ℝ} (v : s≤h) (w : h≤2/3) (r : d30 h≤c) : d30 s≤c := by
  unfold d30 at *
  linarith only [r,mul_nonneg (sub_nonneg.mpr v) (show 0≤4-3*(s+h) by linarith)]

theorem ceiling30 (s : ℝ) : d30 s ≤ 1/3 := by
  unfold d30
  linarith only [sq_nonneg (3*s-2)]

theorem faceA30 (h : Band30 p) (x0 : 64/100≤x) (x1 : x≤76/100)
    (y0 : 76/100≤y) (y1 : y≤82/100) (z0 : 82/100≤z) (z1 : z≤90/100) :
    ga p (18/100) x y z<0 ∧ 0<ga p (22/100) x y z := by
  have t : 0<1-p := by linarith [h.2]
  have lo (v : ℝ) (l : 64/100≤v) (r : v≤90/100) : gl (18/100) v<0 := by
    have d : 3013/10000≤d30 (v-18/100) :=
      floor30 (l:=46/100) (h:=72/100) (by linarith) (by linarith)
        (by norm_num [d30]) (by norm_num [d30])
    unfold d30 at d
    unfold gl
    linarith only [d]
  have hi (v : ℝ) : 0<gl (22/100) v := by
    have d:=ceiling30 (v-22/100)
    unfold d30 at d
    unfold gl
    linarith only [d]
  unfold ga
  exact ⟨add_neg (add_neg (lo x x0 (by linarith))
    (mul_neg_of_pos_of_neg t (lo y (by linarith) (by linarith))))
    (mul_neg_of_pos_of_neg (pow_pos t 2) (lo z (by linarith) z1)),
    add_pos (add_pos (hi x) (mul_pos t (hi y))) (mul_pos (pow_pos t 2) (hi z))⟩

theorem gx30 (p a x y z : ℝ) : gx p a x y z =
  d30 (x-a)-(1-p)^2*(2*x*(1-x))-p*d30 (y-x)-p*(1-p)*d30 (z-x) := by
  unfold gx gl gr d30
  ring

theorem gy30 (p a x y z : ℝ) : gy p a x y z =
  (1-p)*(d30 (y-a)-2*y*(1-y))+p*(d30 (y-x)-d30 (z-y)) := by
  unfold gy gl gr d30
  ring

theorem gz30 (p a x y z : ℝ) : gz p a x y z =
  (1-p)^2*d30 (z-a)+p*(1-p)*d30 (z-x)+p*d30 (z-y)-2*z*(1-z) := by
  unfold gz gr d30
  ring

#print axioms faceA30
end
end LimitPath
