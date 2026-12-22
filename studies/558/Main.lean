import Std
namespace Study558

theorem localWeight (k b c : Nat) (p : b=0 ∨ 4≤b)
    (q : c≤2*k) (r : b=0 → c=0) : 4*c≤2*k*b := by
  rcases p with z|h
  · rw [r z]; simp
  · have t := Nat.mul_le_mul_left (2*k) h
    omega
theorem propagation (l x y z : Nat)
    (h : 4*(x+2*y+2*z)≤4*l+2*(x+y+z)) :
    x+3*y+3*z≤2*l := by omega

-- audit
#print axioms localWeight
#print axioms propagation
end Study558
