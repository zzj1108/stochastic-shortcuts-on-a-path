import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S714
theorem budget (B k l q d K c a u : Nat) (tot : 2*B+56*k=K+c)
    (h : 114*k+a*(58-2*k)+u*(k-d) ≤ c)
    (p : 58-l ≤ a) (r : 58-l-q ≤ u) :
    58*k+(58-l)*(58-2*k)+K+(58-l-q)*(k-d) ≤ 2*B := by
  have x := Nat.mul_le_mul_right (58-2*k) p
  have y := Nat.mul_le_mul_right (k-d) r
  omega
#print axioms budget
end S714
