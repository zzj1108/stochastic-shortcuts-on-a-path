import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S726
theorem long (u T M B : Nat) (lo : 760 ≤ u) (hi : u ≤ B)
    (a : 59*(3248+2*u)+112*(u-58) ≤ 118*B+57*T+2*M)
    (b : 2*T ≤ 1653+3*u) (c : 65*M ≤ 455*u+u*u) :
    1860 ≤ B := by
  by_cases x : B < 1860
  · have v := Nat.mul_le_mul_right (u-760) (show u+760 ≤ 2619 by omega)
    have w := Nat.mul_le_mul_left u lo
    rw [Nat.add_mul, Nat.mul_sub] at v
    omega
  · omega
#print axioms long
end S726
