import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S736
theorem addVar (v w z a b t : Int) (i : v ≤ a) (j : w ≤ b) (k : z ≤ t) :
    v+w+2*z ≤ a+b+2*t := by omega
theorem grows (c d : Nat) (h : c ≤ d) (m : d+d ≤ 3250) :
    c*(3250-c) ≤ d*(3250-d) := by
  have t := Nat.mul_le_mul_left (d-c) (show c ≤ 3250-d by omega)
  rw [Nat.mul_comm (d-c) c] at t
  have u : 3250-c=(3250-d)+(d-c) := by omega
  rw [u, Nat.mul_add]
  have v := Nat.mul_le_mul_right (3250-d) (show c+(d-c) ≤ d by omega)
  rw [Nat.add_mul] at v
  omega
#print axioms addVar
#print axioms grows
end S736
