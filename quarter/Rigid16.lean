import Sharp16
set_option autoImplicit false
set_option maxHeartbeats 12000000
namespace LimitPath
noncomputable section
open intervalIntegral
variable {a b c d s x y : ℝ} {m : D}

variable {i j k l : ℝ}

theorem rigid16 (h : CoreBest16 a b c d) (g : zone16 i j k l x y)
    (f : energy (layout16 i j k l x y) (1/4)≤energy (braid a b c d) (1/4)) :
    i=a ∧ j=b ∧ k=c ∧ l=d ∧ x=a ∧ y=d := by
  have t:=sharp16 h g
  have w : norm16 (i-a) (j-b) (k-c) (l-d)≤0:=by
    linarith only [t,f,abs_nonneg (x-i),abs_nonneg (y-l)]
  have v : |x-i|+|y-l|≤0:=by linarith only [t,f,norm_nn16 (i-a) (j-b) (k-c) (l-d)]
  have q (u : ℝ) (o : u^2≤0) : u=0 := sq_eq_zero_iff.mp (le_antisymm o (sq_nonneg u))
  have n : x=i:=sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith only [v,abs_nonneg (y-l)]))
  have m : y=l:=sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith only [v,abs_nonneg (x-i)]))
  rw [n,m]
  unfold norm16 at w
  refine ⟨sub_eq_zero.mp (q _ ?_),sub_eq_zero.mp (q _ ?_),sub_eq_zero.mp (q _ ?_),
    sub_eq_zero.mp (q _ ?_),sub_eq_zero.mp (q _ ?_),sub_eq_zero.mp (q _ ?_)⟩ <;>
    linarith only [w,sq_nonneg (i-a),sq_nonneg (j-b),sq_nonneg (k-c),sq_nonneg (l-d)]
#print axioms rigid16
end
end LimitPath
