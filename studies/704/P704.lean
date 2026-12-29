import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S704
theorem half (g w t : Nat) (s : w ≤ g) (p : 4*t < g*g)
    (h : w*g+2*(w*(g-w)) ≤ 4*t) : 2*w < g := by
  apply Nat.lt_of_not_ge
  intro a
  have x := Nat.mul_le_mul_right (g-w) a
  rw [Nat.mul_assoc] at x
  have y : g*(g-w)+g*w=g*g := by rw [← Nat.mul_add]; congr 1; omega
  rw [Nat.mul_comm g w] at y
  omega
theorem strict (g w v : Nat) (a : w < v) (b : 2*v ≤ g) :
    w*(g-w) < v*(g-v) := by
  have p := Nat.mul_lt_mul_of_pos_left (show w < g-v by omega)
    (show 0 < v-w by omega)
  have e := congrArg (fun x : Nat => x*(g-v)) (show v=w+(v-w) by omega)
  have h := congrArg (fun x : Nat => w*x) (show g-w=(g-v)+(v-w) by omega)
  simp only [Nat.add_mul, Nat.mul_add] at e h
  rw [Nat.mul_comm (v-w) w] at p
  omega
#print axioms half
#print axioms strict
end S704
