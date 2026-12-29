import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S793
theorem order (s x : Nat) (a : s ≤ 1135) (b : x < 180) :
    1936 ≤ 3250-s-x := by omega
theorem tree (k : Nat) (a : 13 ≤ k) : 170 ≤ 1+k+k*(k-1) := by
  have t := Nat.mul_le_mul a (show 12 ≤ k-1 by omega)
  omega
theorem connected (a b : Nat) (x : 170 ≤ a) (y : a ≤ b)
    (z : 1936 ≤ a+b) (h : 13225*(a*b) ≤ 225*((3250-a)*(3250-b))) : False := by
  have c := Nat.mul_le_mul x (show 968 ≤ b by omega)
  have d := Nat.mul_le_mul (show 3250-a ≤ 3080 by omega)
    (show 3250-b ≤ 2282 by omega)
  omega
#print axioms order
#print axioms tree
#print axioms connected
end S793
