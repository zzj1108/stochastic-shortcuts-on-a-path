import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S838
theorem marks (a n s J : Nat) (x : s ≤ 87) (b : 56*n ≤ 116*s)
    (c : J ≤ a*a+20*a) (d : 441*(a*a) ≤ n*J) : a ≤ 13 := by
  have u := Nat.mul_le_mul_right J (show n ≤ 180 by omega)
  apply Classical.byContradiction
  intro h
  have v := Nat.mul_le_mul_right a (show 14 ≤ a by omega)
  omega
#print axioms marks
end S838
