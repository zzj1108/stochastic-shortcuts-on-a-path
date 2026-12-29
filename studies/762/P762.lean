import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S762
theorem grid : ∀ i : Fin 5, ∀ j : Fin 58,
    let d := 2+2*i.val
    let z := j.val
    2490+56*d+58*z ≤ 3305+z*(3*d+z) := by decide +kernel
theorem push (k d z R : Nat) (h : d+z ≤ k+1)
    (p : 3306+k+z*(k+2*d) ≤ R+57*d+58*z) :
    3305+z*(3*d+z) ≤ R+56*d+58*z := by
  have t := Nat.mul_le_mul_left z h
  simp only [Nat.mul_add, Nat.mul_left_comm z 2, Nat.mul_left_comm z 3] at p t ⊢
  omega
#print axioms grid
#print axioms push
end S762
