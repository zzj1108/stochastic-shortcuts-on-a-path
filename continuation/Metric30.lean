import Classify30
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
open Filter Topology

variable {p a x y z b l m n ε : ℝ} {u v : Output4}

def Cell30 (a x y z : ℝ) :=
  18/100≤a ∧ a≤9/40 ∧ 64/100≤x ∧ x≤82/100 ∧
  76/100≤y ∧ y≤82/100 ∧ 79/100≤z ∧ z≤93/100

def Block30 (v : Output4) := Cell30 v.1 v.2.1 v.2.2.1 v.2.2.2

theorem member30 (hp : Range30 p) : Block30 (site30 p) := by
  obtain ⟨a0,a1,x0,xy,y0,y1,z0,z1⟩:=region30 hp
  exact ⟨a0,a1,x0,xy.le.trans y1,y0,y1,z0,z1⟩

theorem middle30 (r : Cell30 a x y z) (t : Cell30 b l m n) :
    Cell30 ((a+b)/2) ((x+l)/2) ((y+m)/2) ((z+n)/2) := by
  obtain ⟨a0,a1,x0,x1,y0,y1,z0,z1⟩:=r
  obtain ⟨b0,b1,l0,l1,m0,m1,n0,n1⟩:=t
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

def rescale30 (v : Output4) : Output4 := (2*v.1,v.2)
def dist30 (u v : Output4) := ‖rescale30 u-rescale30 v‖

theorem near30 : dist30 u v ≤ ε ↔
    |2*(u.1-v.1)|≤ε ∧ |u.2.1-v.2.1|≤ε ∧ |u.2.2.1-v.2.2.1|≤ε ∧ |u.2.2.2-v.2.2.2|≤ε := by
  simp only [dist30,rescale30,Prod.norm_def,Prod.mk_sub_mk,Prod.fst_sub,Prod.snd_sub,
    Real.norm_eq_abs,max_le_iff,mul_sub]

theorem dist_triangle30 (v u w : Output4) : dist30 v w ≤ dist30 v u+dist30 u w :=
  norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem dist_comm30 (v w : Output4) : dist30 v w=dist30 w v := norm_sub_rev _ _

theorem dist_nonneg30 (u v : Output4) : 0≤dist30 u v := norm_nonneg _

theorem dist_base30 (u v : Output4) : ‖u-v‖ ≤ dist30 u v := by
  obtain ⟨h,j,k,l⟩:=near30.mp (le_refl (dist30 u v))
  simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,max_le_iff,Real.norm_eq_abs]
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  exact ⟨by linarith [abs_nonneg (u.1-v.1)],j,k,l⟩

theorem row30 {c d e f i j k r : ℝ}
    (C : 0≤c) (D : 0≤d) (E : 0≤e) (F : c+d+e+|f| ≤ 3/4)
    (I : |i|≤ε) (J : |j|≤ε) (K : |k|≤ε) (R : |r|≤ε) :
    |c*i+d*j+e*k+f*r| ≤ 3/4*ε := by
  have h:=le_trans (abs_add_le (c*i+d*j+e*k) (f*r))
    (add_le_add (le_trans (abs_add_le (c*i+d*j) (e*k))
      (add_le_add (abs_add_le (c*i) (d*j)) (le_refl _))) (le_refl _))
  simp only [abs_mul,abs_of_nonneg C,abs_of_nonneg D,abs_of_nonneg E] at h
  linarith only [h,mul_le_mul_of_nonneg_right F ((abs_nonneg _).trans I),
    mul_le_mul_of_nonneg_left I C,mul_le_mul_of_nonneg_left J D,
    mul_le_mul_of_nonneg_left K E,mul_le_mul_of_nonneg_left R (abs_nonneg f)]

#print axioms row30
end
end LimitPath
