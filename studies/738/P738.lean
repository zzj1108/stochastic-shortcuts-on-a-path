import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S738
theorem step (y h N R : Nat) (a : N ≤ y*R+y*R) :
    (y+h)*(N*N) ≤ y*((N+R*h)*(N+R*h)) := by
  have e : h*(N*N) ≤ y*(N*(R*h))+y*((R*h)*N) := by
    calc
      _ = N*(N*h) := by ac_rfl
      _ ≤ (y*R+y*R)*(N*h) := Nat.mul_le_mul_right _ a
      _ = _ := by rw [Nat.add_mul]; ac_rfl
  simp only [Nat.add_mul, Nat.mul_add]
  omega
theorem propagate (n x y N R p : Nat) (a : N ≤ y*R+y*R)
    (b : y ≤ x) (t : 0 < y) (c : y*(n-y)*p < N*N) :
    x*(n-x)*p < (N+R*(x-y))*(N+R*(x-y)) := by
  have s := step y (x-y) N R a
  rw [Nat.add_sub_of_le b] at s
  apply Nat.lt_of_mul_lt_mul_left
  apply Nat.lt_of_lt_of_le _ s
  calc
    y*(x*(n-x)*p) = x*(y*(n-x)*p) := by ac_rfl
    _ ≤ x*(y*(n-y)*p) := by
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
    _ < _ := Nat.mul_lt_mul_of_pos_left c (by omega)
#print axioms step
#print axioms propagate
end S738
