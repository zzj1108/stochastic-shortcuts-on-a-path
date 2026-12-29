import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S703
theorem short (g w a t : Nat) (p : g < 2*a)
    (q : w*a ≤ 2*t) (r : 4*t < g*g) : w < g := by
  apply Nat.lt_of_not_ge
  intro b
  have z := Nat.mul_le_mul (show g ≤ w by omega) (show g ≤ 2*a by omega)
  rw [Nat.mul_left_comm w] at z
  omega
theorem essential (g w a t u v : Nat) (p : g < 2*a)
    (s : w < g) (r : 4*t < g*g)
    (i : w*a ≤ u) (j : (g-w)*a ≤ v) (h : u+v=2*t) : False := by
  have e : (g-w)*a+w*a=g*a := by rw [← Nat.add_mul]; congr 1; omega
  have z := Nat.mul_le_mul_left g (show g ≤ 2*a by omega)
  rw [Nat.mul_left_comm g] at z
  omega
#print axioms short
#print axioms essential
end S703
