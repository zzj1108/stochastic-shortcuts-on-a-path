import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S820
theorem light (u l N m B : Nat) (x : 114+2*l ≤ u)
    (p : 10*u ≤ 10*N+6*l) (a : 29*u ≤ B+28*l) (b : B+29*m ≤ 30*N)
    (h : 680*u+18048 ≤ 3*(u*u)+300*N+17*m+460*l) :
    142 ≤ N := by
  by_cases n : N ≤ 141
  · have e : u ≤ 152 := by omega
    have f : m ≤ 32 := by omega
    have g := Nat.mul_le_mul_left u e
    rw [Nat.mul_comm u 152] at g
    omega
  · omega
#print axioms light
end S820
