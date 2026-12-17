import Metric30
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
open Filter Topology

variable {p a x y z : ℝ}

theorem cellA30 (h : Range30 p) (x0 : 64/100≤x) (x1 : x≤82/100)
    (y0 : 76/100≤y) (y1 : y≤82/100) (z0 : 79/100≤z) (z1 : z≤93/100) :
    ga p (18/100) x y z<0 ∧ 0<ga p (9/40) x y z := by
  have t : 0<1-p := by linarith [h.2]
  have lo (v : ℝ) (l : 64/100≤v) (r : v≤93/100) : gl (18/100) v<0 := by
    have d : 3013/10000≤d30 (v-18/100) :=
      floor30 (l:=46/100) (h:=75/100) (by linarith) (by linarith)
        (by norm_num [d30]) (by norm_num [d30])
    unfold d30 at d
    unfold gl
    linarith only [d]
  have hi (v : ℝ) : 0<gl (9/40) v := by
    have d:=ceiling30 (v-9/40)
    unfold d30 at d
    unfold gl
    linarith only [d]
  unfold ga
  exact ⟨add_neg (add_neg (lo x x0 (by linarith))
    (mul_neg_of_pos_of_neg t (lo y (by linarith) (by linarith))))
    (mul_neg_of_pos_of_neg (pow_pos t 2) (lo z (by linarith) z1)),
    add_pos (add_pos (hi x) (mul_pos t (hi y))) (mul_pos (pow_pos t 2) (hi z))⟩


theorem cellX30 (h : Range30 p) (a0 : 18/100≤a) (a1 : a≤9/40) (y0 : 76/100≤y) (y1 : y≤82/100) (z0 : 79/100≤z) (z1 : z≤93/100) :
    gx p a (64/100) y z<0 ∧ 0<gx p a (82/100) y z := by
  obtain ⟨l,u⟩:=h
  have v : 0≤p := by linarith
  have q : 0≤1-p := by linarith
  have t:=mul_nonneg v q
  have r:=sq_nonneg (1-p)
  have s:=mul_nonneg v (sub_nonneg.mpr u)
  rw [gx30,gx30]
  constructor
  · have i : d30 (64/100-a)≤3013/10000 :=
      roof30 (h:=46/100) (by linarith) (by norm_num) (by norm_num [d30])
    have m : 1092/10000≤d30 (y-64/100) :=
      floor30 (l:=12/100) (h:=18/100) (by linarith) (by linarith) (by norm_num [d30]) (by norm_num [d30])
    have n : 1331/10000≤d30 (z-64/100) :=
      floor30 (l:=15/100) (h:=29/100) (by linarith) (by linarith) (by norm_num [d30]) (by norm_num [d30])
    linarith only [l,u,s,sq_nonneg (p-1/4),sq_nonneg p,i,mul_le_mul_of_nonneg_left m v,mul_le_mul_of_nonneg_left n t]
  · have i : 3289/10000≤d30 (82/100-a) :=
      floor30 (l:=59/100) (h:=64/100) (by linarith) (by linarith) (by norm_num [d30]) (by norm_num [d30])
    have m : d30 (y-82/100)≤0/10000 :=
      roof30 (h:=0/100) (by linarith) (by norm_num) (by norm_num [d30])
    have n : d30 (z-82/100)≤1010/10000 :=
      roof30 (h:=11/100) (by linarith) (by norm_num) (by norm_num [d30])
    linarith only [l,u,s,sq_nonneg (p-1/4),sq_nonneg p,i,mul_le_mul_of_nonneg_left m v,mul_le_mul_of_nonneg_left n t]

theorem cellY30 (h : Range30 p) (a0 : 18/100≤a) (a1 : a≤9/40) (x0 : 64/100≤x) (x1 : x≤82/100) (z0 : 79/100≤z) (z1 : z≤93/100) :
    gy p a x (76/100) z<0 ∧ 0<gy p a x (82/100) z := by
  obtain ⟨l,u⟩:=h
  have v : 0≤p := by linarith
  have q : 0≤1-p := by linarith
  have t:=mul_nonneg v q
  have r:=sq_nonneg (1-p)
  have s:=mul_nonneg v (sub_nonneg.mpr u)
  rw [gy30,gy30]
  constructor
  · have i :=ceiling30 (76/100-a)
    have m : d30 (76/100-x)≤1092/10000 :=
      roof30 (h:=12/100) (by linarith) (by norm_num) (by norm_num [d30])
    have n : 293/10000≤d30 (z-76/100) :=
      floor30 (l:=3/100) (h:=17/100) (by linarith) (by linarith) (by norm_num [d30]) (by norm_num [d30])
    linarith only [l,u,s,sq_nonneg (p-1/4),sq_nonneg p,mul_le_mul_of_nonneg_left i q,mul_le_mul_of_nonneg_left m v,mul_le_mul_of_nonneg_left n v]
  · have i : 3294/10000≤d30 (82/100-a) :=
      floor30 (l:=119/200) (h:=64/100) (by linarith) (by linarith) (by norm_num [d30]) (by norm_num [d30])
    have m : 0/10000≤d30 (82/100-x) :=
      floor30 (l:=0/100) (h:=18/100) (by linarith) (by linarith) (by norm_num [d30]) (by norm_num [d30])
    have n : d30 (z-82/100)≤1010/10000 :=
      roof30 (h:=11/100) (by linarith) (by norm_num) (by norm_num [d30])
    linarith only [l,u,s,sq_nonneg (p-1/4),sq_nonneg p,mul_le_mul_of_nonneg_left i q,mul_le_mul_of_nonneg_left m v,mul_le_mul_of_nonneg_left n v]

theorem cellZ30 (h : Range30 p) (a0 : 18/100≤a) (a1 : a≤9/40) (x0 : 64/100≤x) (x1 : x≤82/100) (y0 : 76/100≤y) (y1 : y≤82/100) :
    gz p a x y (79/100)<0 ∧ 0<gz p a x y (93/100) := by
  obtain ⟨l,u⟩:=h
  have v : 0≤p := by linarith
  have q : 0≤1-p := by linarith
  have t:=mul_nonneg v q
  have r:=sq_nonneg (1-p)
  have s:=mul_nonneg v (sub_nonneg.mpr u)
  rw [gz30,gz30]
  constructor
  · have i : d30 (79/100-a)≤3310/10000 :=
      roof30 (h:=61/100) (by linarith) (by norm_num) (by norm_num [d30])
    have m : d30 (79/100-x)≤1332/10000 :=
      roof30 (h:=15/100) (by linarith) (by norm_num) (by norm_num [d30])
    have n : d30 (79/100-y)≤294/10000 :=
      roof30 (h:=3/100) (by linarith) (by norm_num) (by norm_num [d30])
    linarith only [l,u,s,sq_nonneg (p-1/4),sq_nonneg p,mul_le_mul_of_nonneg_left i r,mul_le_mul_of_nonneg_left m t,mul_le_mul_of_nonneg_left n v]
  · have i : 3281/10000≤d30 (93/100-a) :=
      floor30 (l:=70/100) (h:=75/100) (by linarith) (by linarith) (by norm_num [d30]) (by norm_num [d30])
    have m : 1009/10000≤d30 (93/100-x) :=
      floor30 (l:=11/100) (h:=29/100) (by linarith) (by linarith) (by norm_num [d30]) (by norm_num [d30])
    have n : 1009/10000≤d30 (93/100-y) :=
      floor30 (l:=11/100) (h:=17/100) (by linarith) (by linarith) (by norm_num [d30]) (by norm_num [d30])
    linarith only [l,u,s,sq_nonneg (p-1/4),sq_nonneg p,mul_le_mul_of_nonneg_left i r,mul_le_mul_of_nonneg_left m t,mul_le_mul_of_nonneg_left n v]

#print axioms cellA30
#print axioms cellX30
#print axioms cellY30
#print axioms cellZ30
end
end LimitPath
