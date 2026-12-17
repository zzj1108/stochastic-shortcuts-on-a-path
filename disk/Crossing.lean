import Overlap
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a b c d l x y : ℝ}

theorem saving_le (h : a≤c) (e : x≤y) (k : 0≤l) (m : c-a=2*l) (n : a+c=2*b) :
    base x y-onlyEdge (a,c) x y≤2*cap b l x := by
  rw [ray_split h]
  unfold ray
  rw [max_eq_left (show 1-y-(1-x)-|1-x-(1-c)|-|1-a-(1-y)|≤0 by
    linarith [abs_nonneg (1-x-(1-c)),abs_nonneg (1-a-(1-y))]),add_zero]
  apply max_le (mul_nonneg (by norm_num) (cap_nn k _ _))
  have u:=neg_le_abs (c-y)
  have v:=le_abs_self (x-a)
  have w:=neg_le_abs (x-a)
  unfold cap
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ)≤2)]
  exact le_min (by linarith) (by linarith [le_max_right (0:ℝ) (b-x)])

theorem overlap_nn (h : 0≤l) (b x y : ℝ) : 0≤overlap b l x y :=
  mul_nonneg (by norm_num) (le_min (cap_nn h ..) (cap_nn h ..))

theorem forward_cross (hl : 0≤l) (i : b=a+l) (j : c=b+l) (k : d=c+l)
    (r : b+c=1) (h : x≤y) :
    two (a,c) (b,d) x y≤onlyEdge (a,c) x y+onlyEdge (b,d) x y-base x y+overlap b l x y := by
  have u:=saving_le (show a≤c by linarith) h hl (by linarith) (b:=b) (by linarith)
  have v : base x y-onlyEdge (b,d) x y≤2*cap b l (1-y) := by
    rw [ray_split (show b≤d by linarith)]
    unfold ray
    rw [max_eq_left (show 1-y-(1-x)-|1-x-(1-d)|-|1-b-(1-y)|≤0 by
      linarith [abs_nonneg (1-x-(1-d)),abs_nonneg (1-b-(1-y))]),add_zero]
    apply max_le (mul_nonneg (by norm_num) (cap_nn hl _ _))
    have t:=neg_le_abs (x-b)
    have z:=le_abs_self (d-y)
    have w:=neg_le_abs (d-y)
    unfold cap
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ)≤2)]
    exact le_min (by linarith) (by linarith [le_max_right (0:ℝ) (b-(1-y))])
  have s : two (a,c) (b,d) x y≤onlyEdge (a,c) x y := keep _ 0 b d x y
  have t : two (a,c) (b,d) x y≤onlyEdge (b,d) x y := by rw [two_symm];exact keep _ 0 a c x y
  unfold overlap
  rcases le_total (cap b l x) (cap b l (1-y)) with q|q
  · rw [min_eq_left q];linarith
  · rw [min_eq_right q];linarith

theorem cross_point (hl : 0≤l) (i : b=a+l) (j : c=b+l) (k : d=c+l)
    (r : b+c=1) (x y : ℝ) :
    two (a,c) (b,d) x y≤onlyEdge (a,c) x y+onlyEdge (b,d) x y-base x y+
      overlap b l x y+overlap b l (1-x) (1-y) := by
  rcases le_total x y with h|h
  · exact (forward_cross hl i j k r h).trans (le_add_of_nonneg_right (overlap_nn hl ..))
  have s : Pseudo (two (a,c) (b,d)):=inserted (one_pseudo a c) le_rfl b d
  rw [s.sym,(one_pseudo a c).sym,(one_pseudo b d).sym,initial.sym,
    show overlap b l (1-x) (1-y)=overlap b l y x by unfold overlap;rw [sub_sub_cancel,min_comm]]
  linarith only [forward_cross hl i j k r h,overlap_nn hl b x y]
#print axioms cross_point
end
end LimitPath
