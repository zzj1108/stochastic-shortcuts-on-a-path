import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S845
theorem returns (l h j T P m : Nat) (a : 50 ≤ h) (b : 270 ≤ l+h)
    (c : 55*h ≤ j+h*h) (d : 4*l+9*h+T ≤ 10*P+9*m)
    (e : 2*l+j ≤ 6*T+2*m) : 143 ≤ P+m := by
  by_cases q : 55 ≤ h
  · omega
  · have u := Nat.mul_le_mul_right (h-50) (show h ≤ 55 by omega)
    rw [Nat.mul_sub,Nat.mul_sub] at u
    have v := Nat.mul_le_mul_left h a
    have y := Nat.mul_le_mul_left 55 a
    omega
#print axioms returns
end S845
