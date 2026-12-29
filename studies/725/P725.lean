import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S725
theorem selected (k q : Nat) (b : q ≤ 57) (s : 58 ≤ k+q) :
    k*q+59*58 ≤ k*(58-k)+59*(k+q) := by
  by_cases h : k ≤ 58
  · have a := Nat.mul_le_mul_right (k+q-58) (show k ≤ 59 by omega)
    have z := Nat.mul_le_mul_left k s
    rw [Nat.mul_sub,Nat.mul_add] at a
    rw [Nat.mul_add] at z
    rw [Nat.mul_sub]; omega
  · have a := Nat.mul_le_mul_right (k-58) b
    have e := Nat.mul_le_mul_right q (show 58 ≤ k by omega)
    rw [Nat.mul_sub,Nat.mul_comm q] at a
    omega
theorem other (k q : Nat) (l : 2 ≤ k) (p : k%2=0) (b : q ≤ 57) :
    k*q+112 ≤ k*(58-k)+59*(k-2)+2*q := by
  have a := Nat.mul_le_mul_right (k-2) b
  have e := Nat.mul_le_mul_right q l
  rw [Nat.mul_sub, Nat.mul_comm q k] at a
  by_cases h : 58 ≤ k
  · omega
  have c : ∀ i : Fin 57, 2 ≤ i.val →
      112 ≤ i.val*(58-i.val) := by decide +kernel
  have w : 112 ≤ k*(58-k) := c ⟨k,by omega⟩ l
  omega
#print axioms selected
#print axioms other
end S725
