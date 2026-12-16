import HubMain
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a b c d m l e x y P Q : ℝ}

theorem straight_saving (h : a≤c) (g : x≤y) (j : a+c=2*m) (k : c-a=2*l) :
    base x y-onlyEdge (a,c) x y=2*max 0 (min (min l (y-x-l)) (min (m-x) (y-m))) := by
  rw [ray_split h]
  unfold ray
  rw [max_eq_left (show 1-y-(1-x)-|1-x-(1-c)|-|1-a-(1-y)|≤0 by
    linarith [abs_nonneg (1-x-(1-c)),abs_nonneg (1-a-(1-y))]),add_zero,
    mul_max_of_nonneg _ _ (by norm_num : (0:ℝ)≤2),mul_zero]
  congr 1
  simp only [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ)≤2)]
  apply le_antisymm
  · simp only [le_min_iff]
    have s:=le_abs_self (x-a)
    have t:=neg_le_abs (x-a)
    have f:=le_abs_self (c-y)
    have u:=neg_le_abs (c-y)
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  · simp only [min_le_iff]
    rcases le_total 0 (x-a) with r|r <;> rcases le_total 0 (c-y) with s|s <;>
      (first | rw [abs_of_nonneg r] | rw [abs_of_nonpos r]) <;>
      (first | rw [abs_of_nonneg s] | rw [abs_of_nonpos s]) <;>
      first | exact Or.inl (Or.inl (by linarith)) | exact Or.inl (Or.inr (by linarith))
            | exact Or.inr (Or.inl (by linarith)) | exact Or.inr (Or.inr (by linarith))

def dome (e P : ℝ) := max 0 (min (e-P) P)
def clipped (l P : ℝ) := min l (max 0 P)
theorem defect_side (hl : 0≤l) (he : e≤l) (h : P≤Q) :
    max 0 (min (min l (P+Q-e)) P) =
    min (clipped l P) (clipped l Q)-min (dome e P) (dome e Q) := by
  have t : clipped l P≤clipped l Q:=min_le_min_left _ (max_le_max_left _ h)
  rw [min_eq_left t]
  unfold clipped dome
  rcases le_total e Q with i|i
  · rw [max_eq_left ((min_le_left ..).trans (sub_nonpos.mpr i)),min_eq_right (le_max_left ..),
      sub_zero,min_assoc,min_eq_right (by linarith : P≤P+Q-e),max_min_distrib_left,
      max_eq_right hl]
  rw [min_eq_right (by linarith : P+Q-e≤l),min_eq_left (by linarith : P+Q-e≤P),
    min_eq_right (max_le hl (by linarith : P≤l))]
  rcases le_total (P+Q) e with g|g
  · rw [max_eq_left (by linarith : P+Q-e≤0),min_eq_right (by linarith : P≤e-P),
      min_eq_left (max_le_max_left _ (le_min (by linarith) h)),sub_self]
  · rw [max_eq_right (by linarith : 0≤P+Q-e),max_eq_right (by linarith : 0≤P),
      min_eq_left (by linarith : e-Q≤Q),max_eq_right (sub_nonneg.mpr i),
      min_eq_right ((le_min (by linarith) (by linarith) : e-Q≤min (e-P) P).trans (le_max_right ..))]
    ring

theorem fold_loss (hl : 0≤l) (he : e≤l) (P Q : ℝ) :
    max 0 (min (min l (P+Q-e)) (min P Q)) =
    min (clipped l P) (clipped l Q)-min (dome e P) (dome e Q) := by
  rcases le_total P Q with q|q
  · rw [min_eq_left q];exact defect_side hl he q
  rw [min_eq_right q,add_comm P Q,min_comm (clipped l P),min_comm (dome e P)]
  exact defect_side hl he q
#print axioms fold_loss
end
end LimitPath
