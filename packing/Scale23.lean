import Greedy23
import Dispersion
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a b c x y z t p r : ℝ} {u v : Trio}

def constant23 : Trio := fun _=>anchor
theorem anchor_three23 : constant23∈box 3 ∧ Three23 constant23 := by
  obtain ⟨l,m,n⟩:=anchor_valid
  exact ⟨mem_of_valid fun _=>anchor_valid,
    ⟨anchor.1,anchor.2,anchor.2,l,m,le_rfl,n,fun _=>⟨Or.inl rfl,Or.inr (Or.inl rfl)⟩⟩⟩

theorem radius_sum23 (v : u∈box 3) : R u≤6 := by
  have h (i : Fin 3) : radius (u i)≤2 := by
    obtain ⟨l,m,n⟩:=anchor_valid
    obtain ⟨a0,b0,c0⟩:=valid_of_mem v i
    unfold radius delta
    exact (add_le_add (show |(u i).1-anchor.1|≤1 by rw [abs_le];constructor <;> linarith)
      (show |(u i).2-anchor.2|≤1 by rw [abs_le];constructor <;> linarith)).trans (by norm_num)
  unfold R
  linarith only [h 0,h 1,h 2]

theorem cubic_upper23 (hp : 0<p) (hq : p≤1) (h : u∈box 3) :
    energy constant23 p≤energy u p+96*p^3 := by
  unfold constant23
  rw [repeated]
  have f:=(lower_cost h ⟨hp.le,hq⟩).1
  have z:=R_nn u
  rcases le_total p (1/2) with k|k
  · have d : 1/4≤(1-p)^2:=by linarith only [k,sq_nonneg (1/2-p)]
    linarith only [f,mul_le_mul_of_nonneg_right d (show 0≤p*(R u)^2 by positivity),
      mul_nonneg hp.le (sq_nonneg (R u-96*p)),mul_nonneg (pow_nonneg hp.le 3) z]
  · linarith only [f,show 0≤p*(1-p)^2*(R u)^2 by positivity,
      mul_nonneg (pow_nonneg hp.le 3) z,mul_le_mul_of_nonneg_left (radius_sum23 h) (sq_nonneg p),
      mul_le_mul_of_nonneg_left k (sq_nonneg p),pow_pos hp 3]

theorem around23 (g : End23 u x) : |x-anchor.1|≤R u ∨ |x-anchor.2|≤R u := by
  obtain ⟨i,d⟩:=g
  have z : radius (u i)≤R u := by
    unfold R
    have e : i=0 ∨ i=1 ∨ i=2:=by omega
    rcases e with rfl|rfl|rfl <;> linarith only [rad_nn (u 0),rad_nn (u 1),rad_nn (u 2)]
  unfold radius delta at z
  rcases d with rfl|rfl
  · exact Or.inl (by linarith only [z,abs_nonneg ((u i).2-anchor.2)])
  · exact Or.inr (by linarith only [z,abs_nonneg ((u i).1-anchor.1)])

theorem packing_upper23 (hp : 0<p) (hq : p≤1) (h : Best u p) :
    ¬Four23 u (384*p) := by
  have k : 2*R u≤384*p := by
    rcases le_total p (1/2) with v|v
    · have d : 1/4≤(1-p)^2:=by linarith only [v,sq_nonneg (1/2-p)]
      linarith only [mul_le_mul_of_nonneg_right d (R_nn u),(spread hp hq h).2.2]
    · linarith only [v,radius_sum23 h.1]
  rintro ⟨a,b,c,_,ha,hb,hc,_,ab,bc,_⟩
  rcases around23 ha with f|f <;> rcases around23 hb with g|g <;> rcases around23 hc with j|j <;>
    linarith only [abs_le.mp f,abs_le.mp g,abs_le.mp j,k,ab,bc,hp]

#print axioms anchor_three23
#print axioms cubic_upper23
#print axioms packing_upper23
end
end LimitPath
