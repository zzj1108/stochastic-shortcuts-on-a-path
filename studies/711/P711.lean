import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S711
theorem indicator (m : Nat) : m ≤ m%2+m*(m-1) := by
  by_cases a : m ≤ 1
  · omega
  have b := Nat.mul_le_mul_left m (show 1 ≤ m-1 by omega)
  rw [Nat.mul_one] at b
  omega
theorem outside (r t i a p q h : Nat) (x : p+i=r*t)
    (y : q+i+a+t=t*t) (z : p ≤ h+q) :
    r*t+t+a ≤ h+t*t := by omega
theorem rangeBound : ∀ t : Fin 57, 2 ≤ t.val →
    112 ≤ t.val*(58-t.val) := by decide +kernel
#print axioms indicator
#print axioms outside
#print axioms rangeBound
end S711
