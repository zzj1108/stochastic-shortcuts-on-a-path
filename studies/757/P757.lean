import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S757
theorem large (R k z : Nat) (r : R ≤ 2412) (a : z ≤ 57)
    (p : k%2=0) (q : 112*z+112*(57-z) ≤ R+56*k) : 72 ≤ k := by omega
theorem normal (R k d z : Nat) (p : d ≤ k) (a : z ≤ 57)
    (q : z*(2*k+d)+(57-z)*(58+k-d) ≤ R+56*k) :
    3306+k+z*(k+2*d) ≤ R+57*d+58*z := by
  have h : z*(58+k-d) ≤ 57*(58+k-d) := Nat.mul_le_mul_right _ a
  have h' : z*d ≤ z*(58+k) := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.sub_mul] at q
  simp only [Nat.mul_sub,Nat.mul_add,Nat.mul_left_comm z 2] at q h h' ⊢
  omega
#print axioms large
#print axioms normal
end S757
