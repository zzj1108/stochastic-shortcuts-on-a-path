import Std
namespace Study454

theorem forty (a b c d : Nat) (n : a+b+c+d=40) (m : b+2*c+3*d=80)
    (cap : c+3*d≤40) : c=40 ∧ a+b+d=0 := by omega
theorem pairing (t : Nat) : 3*t≠4*20 := by omega
theorem symmetry (p r : Nat) (n : 2*p+r=6) (h : r=0 ∨ 3≤r) (b : r≤3) :
    p=3 ∧ r=0 := by omega

-- audit
#print axioms forty
#print axioms pairing
#print axioms symmetry
end Study454
