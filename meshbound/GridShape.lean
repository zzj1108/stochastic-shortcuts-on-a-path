import Rounding15
set_option autoImplicit false
set_option maxHeartbeats 12000000
namespace LimitPath
noncomputable section
open intervalIntegral
variable {p : ℝ} {m : D}

variable {n : ℕ} {v : Plan n 3}
def VertexWide15 (v : Plan n 3) : Prop :=
  ∃ (a b c d : Fin n) (i j k : Fin 3), Order3 i j k ∧
    v i=(a,c) ∧ v j=(a,d) ∧ v k=(b,d) ∧ a.val≤b.val ∧ b.val≤c.val ∧ c.val≤d.val ∧
    a.val+d.val+1=n ∧ b.val+c.val+1=n ∧ b.val-a.val≤c.val-b.val

def midpoint15 (x : Fin n) := ((x.val:ℝ)+1/2)/n

theorem centered15 (h : VertexWide15 v) {p : ℝ} (hp : Prob p) :
    ∃ u∈wideSet,energy u p≤energy (draw v) p+3*p*(2*((1/2:ℝ)/n)) := by
  obtain ⟨a,b,c,d,i,j,k,g,f,l,r,ab,bc,cd,ad,br,t⟩:=h
  have hn : 0<n:=Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
  have N : 0<(n:ℝ):=by exact_mod_cast hn
  have F (x y : Fin n) (z : x.val+y.val+1=n) : 1-midpoint15 x=midpoint15 y := by
    have u : (x.val:ℝ)+y.val+1=n:=by exact_mod_cast z
    unfold midpoint15
    field_simp
    linarith
  have w : admissible (midpoint15 a) (midpoint15 b) := by
    have H : (a.val:ℝ)≤b.val:=by exact_mod_cast ab
    have M : 3*(b.val:ℝ)+1≤(n:ℝ)+a.val:=by
      exact_mod_cast (by omega : 3*b.val+1≤n+a.val)
    unfold admissible midpoint15
    refine ⟨by positivity,?_,?_⟩
    · apply div_le_div_of_nonneg_right _ N.le;linarith
    · rw [← mul_div_assoc,show 1+((a.val:ℝ)+1/2)/n=(n+((a.val:ℝ)+1/2))/(n:ℝ) by rw [add_div (n:ℝ) _ _,div_self N.ne'],div_le_div_iff_of_pos_right N]
      linarith
  refine ⟨_,⟨_,_,w,rfl⟩,?_⟩
  let V:=braid (pt n a.val) (pt n b.val) (pt n c.val) (pt n d.val)
  have e : Matching V (draw v) i j k := by
    unfold Matching draw
    rw [f,l,r]
    exact ⟨rfl,rfl,rfl⟩
  rw [perm_energy p g e]
  have j0 (x : Fin n) : |midpoint15 x-pt n x.val|≤(1/2:ℝ)/n:=by
    unfold midpoint15 pt
    rw [← sub_div,add_sub_cancel_left,abs_of_pos (by positivity)]
  unfold strip
  rw [F b c br,F a d ad]
  apply (move _ V hp).trans
  norm_num only [Nat.cast_ofNat]
  apply add_le_add_left
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (braid_move (by positivity) (j0 a) (j0 b) (j0 c) (j0 d)) (by norm_num))
    (mul_nonneg (by norm_num) hp.1)
#print axioms centered15
end
end LimitPath
