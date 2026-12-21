import Std
namespace Study407

theorem sizes : 3250-5-5*55=2970 ∧ 275*54=5*2970 ∧ 2970-1-270=2699 := by decide
theorem mult (r s : Nat) (size : r+s=2699)
    (trace : 52+7*r=270+8*s) : r=1454 ∧ s=1245 := by omega
theorem cost (a b : Nat) (lo : a≤2*b) : a*b+a*a≤6*(b*b) := by
  have h := Nat.mul_le_mul lo lo
  have g := Nat.mul_le_mul_right b lo
  rw [Nat.mul_mul_mul_comm 2 b 2 b] at h
  rw [Nat.mul_assoc] at g
  omega
theorem unique (j x y a t : Nat) (p : 0<j)
    (f : t=a+2*j*x) (g : t=a+2*j*y) : x=y :=
  Nat.eq_of_mul_eq_mul_left (show 0<2*j by omega) (by omega)

-- audit
#print axioms sizes
#print axioms mult
#print axioms cost
#print axioms unique
end Study407
