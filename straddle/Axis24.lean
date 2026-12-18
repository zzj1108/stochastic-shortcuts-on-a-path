import Minimum
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a b c x y z t p r : ℝ} {u v : Trio}
variable {h q s d : ℝ} {i j k : Fin 3}

theorem axis_gap24 (g : r≤h) :
    (h-r)^2/2+(h-r)*(r-|x-y|)≤axis h x y z := by
  have f (a b c : ℝ) (ab : a≤b) (bc : b≤c) :
      (h-r)^2/2+(h-r)*(r-(b-a))≤axis h a b c ∧
      (h-r)^2/2+(h-r)*(r-(c-b))≤axis h a b c ∧
      (h-r)^2/2+(h-r)*(r-(c-a))≤axis h a b c := by
    rw [sorted_axis h ab bc]
    have t : (h-r)^2/2+(h-r)*(r-(b-a))≤(a+h)^2+b^2+(c-h)^2 := by
      linarith only [sq_nonneg (2*a+h+r),sq_nonneg (2*b+h-r),sq_nonneg (c-h)]
    have w : (h-r)^2/2+(h-r)*(r-(c-b))≤(a+h)^2+b^2+(c-h)^2 := by
      linarith only [sq_nonneg (a+h),sq_nonneg (2*b-h+r),sq_nonneg (2*c-h-r)]
    exact ⟨t,w,by linarith only [t,mul_nonneg (sub_nonneg.mpr g) (sub_nonneg.mpr bc)]⟩
  have b (a b c : ℝ) (ab : a≤b) :
      (h-r)^2/2+(h-r)*(r-|a-b|)≤axis h a b c := by
    rw [abs_of_nonpos (sub_nonpos.mpr ab),neg_sub]
    rcases le_total b c with t|t
    · exact (f a b c ab t).1
    rw [axis23]
    rcases le_total a c with k0|k0
    · exact (f a c b k0 t).2.2
    rw [axis12]
    exact (f c a b k0 ab).2.1
  rcases le_total x y with t|t
  · exact b x y z t
  rw [axis12,abs_sub_comm]
  exact b y x z t

theorem pair_err24 (a : Vec3) (g : r≤h) (ne : i≠j) :
    (h-r)^2/2+(h-r)*(r-|a i-a j|)≤err h a := by
  have e : (i=0 ∧ j=1) ∨ (i=0 ∧ j=2) ∨ (i=1 ∧ j=0) ∨ (i=1 ∧ j=2) ∨
      (i=2 ∧ j=0) ∨ (i=2 ∧ j=1) := by omega
  unfold err
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact axis_gap24 g
  · rw [axis23];exact axis_gap24 g
  · rw [axis12];exact axis_gap24 g
  · rw [axis12,axis23];exact axis_gap24 g
  · rw [axis23,axis12];exact axis_gap24 g
  · rw [axis13];exact axis_gap24 g

theorem pair_fee24 (w : Trio) (ne : i≠j) : fee (w i) (w j)≤fees w := by
  have f (a b : Edge) : fee a b=fee b a := by
    unfold fee
    rw [reduced,reduced,abs_sub_comm (dt a),abs_sub_comm (dz a)]
  have e : (i=0 ∧ j=1) ∨ (i=0 ∧ j=2) ∨ (i=1 ∧ j=0) ∨ (i=1 ∧ j=2) ∨
      (i=2 ∧ j=0) ∨ (i=2 ∧ j=1) := by omega
  unfold fees
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    try simp only [f (w 1) (w 0),f (w 2) (w 0),f (w 2) (w 1)]
  all_goals linarith only [fee_nn (w 0) (w 1),fee_nn (w 0) (w 2),fee_nn (w 1) (w 2)]

#print axioms pair_err24
#print axioms pair_fee24
end
end LimitPath
