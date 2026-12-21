import Std
namespace Study393

set_option maxRecDepth 20000
set_option exponentiation.threshold 3000000
set_option maxHeartbeats 10000000
def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fac n

theorem names : fac 3250 < 2^33234 ∧ (fac 57)^3250 < 2^827078 := by decide +kernel

theorem coords : 3250*(57*56*55/6)=95095000 ∧ 124424+33234+827078=984736 := by decide

theorem gap (rank dim : Nat) (lo : 46623≤rank) (de : dim=2446080+rank) :
    984736+1507967≤dim ∧ 160816+33234+827078+1471575≤dim := by omega

theorem scaled (r f : Nat) (up : r<2^984736) (lo : 2^2492703≤f) :
    r*2^1507967<f := by
  have t := Nat.mul_lt_mul_of_pos_right up (show 0<2^1507967 by exact Nat.pow_pos (by decide))
  rw [← Nat.pow_add] at t
  exact Nat.lt_of_lt_of_le t lo

-- audit
#print axioms names
#print axioms coords
#print axioms gap
#print axioms scaled
end Study393
