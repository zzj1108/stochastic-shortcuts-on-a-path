import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S718
theorem charge (g r a p : Nat) (h : 2 ≤ g) (par : r%2=0)
    (one : r=0 → p ≤ 2*a) (all : p ≤ g+r+a) :
    2*p ≤ (g+2)*(r+a) := by
  rw [Nat.add_mul]
  by_cases b : r=0
  · have l := Nat.mul_le_mul_right (r+a) h
    omega
  · have l := Nat.mul_le_mul_left g (show 2 ≤ r+a by omega)
    omega
theorem add (g p q x y : Nat) (a : 2*p ≤ (g+2)*x)
    (b : 2*q ≤ (g+2)*y) : 2*(p+q) ≤ (g+2)*(x+y) := by
  rw [Nat.mul_add (g+2)]
  omega
#print axioms charge
#print axioms add
end S718
