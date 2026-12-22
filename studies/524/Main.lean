import Std
namespace Study524

theorem code (x y : Int) (p : x=0 ∨ x=1)
    (h : y=54*x+56-55) : (x=0 ∧ y=1) ∨ (x=1 ∧ y=55) := by omega
theorem incidence (p q l : Nat) (n : 1≤q) (h : p=q*q)
    (c : q*l=2*p) : l=q+q := by
  apply Nat.eq_of_mul_eq_mul_left n
  rw [c,h,Nat.mul_add]
  omega
theorem complete (q l missing r : Nat) (p : l=q+q)
    (s : q+r=l) (h : q+missing=r) : r=q ∧ missing=0 := by omega

-- audit
#print axioms code
#print axioms incidence
#print axioms complete
end Study524
