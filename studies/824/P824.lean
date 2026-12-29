import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S824
def need (p q b : Nat) :=
  if 57*q ≤ b then 0 else if q ≤ p then 99 else (57*q-b-1)/(q-p)+1
theorem invert (p q b z : Nat) (a : z ≤ 57)
    (h : p*z+q*(57-z) ≤ b) : need p q b ≤ z := by
  rw [Nat.mul_sub,Nat.mul_comm q 57] at h
  have u := Nat.mul_le_mul_left q a
  rw [Nat.mul_comm q 57] at u
  unfold need
  split
  · omega
  · split
    next f =>
      have e := Nat.mul_le_mul_right z f
      omega
    next f =>
      apply Nat.succ_le_of_lt
      apply (Nat.div_lt_iff_lt_mul (show 0 < q-p by omega)).2
      rw [Nat.mul_sub,Nat.mul_comm z q,Nat.mul_comm z p]
      omega
#print axioms invert
end S824
