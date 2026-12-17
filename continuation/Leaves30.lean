import Faces30
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
open Filter Topology

variable {p a x y z : ℝ}

theorem faceX30 (h : Band30 p) (a0 : 18/100≤a) (a1 : a≤22/100) (y0 : 76/100≤y) (y1 : y≤82/100) (z0 : 82/100≤z) (z1 : z≤90/100) :
    gx p a (64/100) y z<0 ∧ 0<gx p a (76/100) y z := by
  obtain ⟨l,u⟩:=h
  have v : 0≤p := by linarith
  have q : 0≤1-p := by linarith
  have t:=mul_nonneg v q
  have r:=sq_nonneg (1-p)
  have s:=mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr u)
  rw [gx30,gx30]
  constructor
  · have i : d30 (64/100-a)≤3013/10000 :=
      roof30 (h:=46/100) (by linarith) (by norm_num) (by norm_num [d30])
    have m : 1092/10000≤d30 (y-64/100) :=
      floor30 (l:=12/100) (h:=18/100) (by linarith) (by linarith) (by norm_num [d30]) (by norm_num [d30])
    have n : 1557/10000≤d30 (z-64/100) :=
      floor30 (l:=18/100) (h:=26/100) (by linarith) (by linarith) (by norm_num [d30]) (by norm_num [d30])
    linarith only [l,u,s,sq_nonneg (p-1/4),sq_nonneg (p-1/8),i,mul_le_mul_of_nonneg_left m v,mul_le_mul_of_nonneg_left n t]
  · have i : 3213/10000≤d30 (76/100-a) :=
      floor30 (l:=54/100) (h:=58/100) (by linarith) (by linarith) (by norm_num [d30]) (by norm_num [d30])
    have m : d30 (y-76/100)≤573/10000 :=
      roof30 (h:=6/100) (by linarith) (by norm_num) (by norm_num [d30])
    have n : d30 (z-76/100)≤1253/10000 :=
      roof30 (h:=14/100) (by linarith) (by norm_num) (by norm_num [d30])
    linarith only [l,u,s,sq_nonneg (p-1/4),sq_nonneg (p-1/8),i,mul_le_mul_of_nonneg_left m v,mul_le_mul_of_nonneg_left n t]

theorem faceY30 (h : Band30 p) (a0 : 18/100≤a) (a1 : a≤22/100) (x0 : 64/100≤x) (x1 : x≤76/100) (z0 : 82/100≤z) (z1 : z≤90/100) :
    gy p a x (76/100) z<0 ∧ 0<gy p a x (82/100) z := by
  obtain ⟨l,u⟩:=h
  have v : 0≤p := by linarith
  have q : 0≤1-p := by linarith
  have t:=mul_nonneg v q
  have r:=sq_nonneg (1-p)
  have s:=mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr u)
  rw [gy30,gy30]
  constructor
  · have i :=ceiling30 (76/100-a)
    have m : d30 (76/100-x)≤1092/10000 :=
      roof30 (h:=12/100) (by linarith) (by norm_num) (by norm_num [d30])
    have n : 573/10000≤d30 (z-76/100) :=
      floor30 (l:=6/100) (h:=14/100) (by linarith) (by linarith) (by norm_num [d30]) (by norm_num [d30])
    linarith only [l,u,s,sq_nonneg (p-1/4),sq_nonneg (p-1/8),mul_le_mul_of_nonneg_left i q,mul_le_mul_of_nonneg_left m v,mul_le_mul_of_nonneg_left n v]
  · have i : 3300/10000≤d30 (82/100-a) :=
      floor30 (l:=60/100) (h:=64/100) (by linarith) (by linarith) (by norm_num [d30]) (by norm_num [d30])
    have m : 573/10000≤d30 (82/100-x) :=
      floor30 (l:=6/100) (h:=18/100) (by linarith) (by linarith) (by norm_num [d30]) (by norm_num [d30])
    have n : d30 (z-82/100)≤752/10000 :=
      roof30 (h:=8/100) (by linarith) (by norm_num) (by norm_num [d30])
    linarith only [l,u,s,sq_nonneg (p-1/4),sq_nonneg (p-1/8),mul_le_mul_of_nonneg_left i q,mul_le_mul_of_nonneg_left m v,mul_le_mul_of_nonneg_left n v]

theorem faceZ30 (h : Band30 p) (a0 : 18/100≤a) (a1 : a≤22/100) (x0 : 64/100≤x) (x1 : x≤76/100) (y0 : 76/100≤y) (y1 : y≤82/100) :
    gz p a x y (82/100)<0 ∧ 0<gz p a x y (90/100) := by
  obtain ⟨l,u⟩:=h
  have v : 0≤p := by linarith
  have q : 0≤1-p := by linarith
  have t:=mul_nonneg v q
  have r:=sq_nonneg (1-p)
  have s:=mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr u)
  rw [gz30,gz30]
  constructor
  · have i :=ceiling30 (82/100-a)
    have m : d30 (82/100-x)≤1557/10000 :=
      roof30 (h:=18/100) (by linarith) (by norm_num) (by norm_num [d30])
    have n : d30 (82/100-y)≤573/10000 :=
      roof30 (h:=6/100) (by linarith) (by norm_num) (by norm_num [d30])
    linarith only [l,u,s,sq_nonneg (p-1/4),sq_nonneg (p-1/8),mul_le_mul_of_nonneg_left i r,mul_le_mul_of_nonneg_left m t,mul_le_mul_of_nonneg_left n v]
  · have i : 3312/10000≤d30 (90/100-a) :=
      floor30 (l:=68/100) (h:=72/100) (by linarith) (by linarith) (by norm_num [d30]) (by norm_num [d30])
    have m : 1253/10000≤d30 (90/100-x) :=
      floor30 (l:=14/100) (h:=26/100) (by linarith) (by linarith) (by norm_num [d30]) (by norm_num [d30])
    have n : 752/10000≤d30 (90/100-y) :=
      floor30 (l:=8/100) (h:=14/100) (by linarith) (by linarith) (by norm_num [d30]) (by norm_num [d30])
    linarith only [l,u,s,sq_nonneg (p-1/4),sq_nonneg (p-1/8),mul_le_mul_of_nonneg_left i r,mul_le_mul_of_nonneg_left m t,mul_le_mul_of_nonneg_left n v]

#print axioms faceX30
#print axioms faceY30
#print axioms faceZ30
end
end LimitPath
