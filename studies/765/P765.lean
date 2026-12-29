import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S765
theorem tangent (g a : Nat) : 2*a*g ≤ g*(g-1)+a*(a+1) := by
  have t : g ≤ g*g := by
    by_cases b : 0 < g
    · simpa using Nat.mul_le_mul_left g (show 1 ≤ g by omega)
    · simp [show g=0 by omega]
  by_cases h : g ≤ a
  · have b := Nat.mul_le_mul_left (a-g) (show g ≤ a+1 by omega)
    have e := Nat.mul_le_mul_right g h
    have f := Nat.mul_le_mul_right (a+1) h
    rw [Nat.sub_mul, Nat.sub_mul] at b
    simp only [Nat.sub_mul,Nat.mul_add,Nat.mul_sub,Nat.mul_one,Nat.mul_comm g a,Nat.mul_assoc] at b e f ⊢
    omega
  · have b := Nat.mul_le_mul_left (g-a) (show a+1 ≤ g by omega)
    have e := Nat.mul_le_mul_right g (show a ≤ g by omega)
    have f := Nat.mul_le_mul_right (a+1) (show a ≤ g by omega)
    rw [Nat.sub_mul, Nat.sub_mul] at b
    simp only [Nat.sub_mul,Nat.mul_add,Nat.mul_sub,Nat.mul_one,Nat.mul_comm g a,Nat.mul_assoc] at b e f ⊢
    omega
#print axioms tangent
end S765
