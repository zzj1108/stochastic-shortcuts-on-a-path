import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S815
theorem repeatCost (p : Nat) (a : 2 ≤ p) : p ≤ 2*(p-1) ∧
    2*(p-1) ≤ p*(p-1) := by
  have q := Nat.mul_le_mul_right (p-1) a
  omega
theorem price (P E L B I F J : Nat) (e : E ≤ L) (f : I ≤ F)
    (a : 20*P ≤ 2*E+B+I+3*(F-I)) (b : E ≤ 5*J) :
    20*P+2*I ≤ 2*L+B+3*F ∧ 20*P+2*I ≤ 10*J+B+3*F := by omega
#print axioms repeatCost
#print axioms price
end S815
