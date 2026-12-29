import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S727
theorem price (w h l K B u : Nat) (n : w+h+l=u) (s : w ≤ 58)
    (r : 58 ≤ w+h) (k : 4 ≤ K) (b : K*h+4*l ≤ 2*B) :
    K*(58-w)+4*(u-58) ≤ 2*B := by
  have a := Nat.mul_le_mul_left (K-4) (show 58-w ≤ h by omega)
  have q := Nat.mul_le_mul_right h k
  rw [Nat.sub_mul,Nat.sub_mul] at a
  omega
#print axioms price
end S727
