import Std
namespace Study477

theorem density (h a b x y z : Nat) (aa : a≤3) (bb : b≤3)
    (nonempty : 1≤h+a+b) (u : x≤h) (v : y≤a+b)
    (r : h=0 ∨ h=6 ∨ x<h) (s : a+b=0 ∨ a+b=6 ∨ y<a+b)
    (t : y≤2*a ∧ y≤2*b) (l : z≤h ∧ z≤2*a) :
    11*(x+y+z)+18≤18*(h+a+b) := by omega
theorem blocking (p r v e n : Nat) (a : v+12*p=12*9831360)
    (b : e+12*r=18*517440) (c : 2*r≤3*p)
    (d : 18*n+11*e≤18*v) : n≤112284480 := by omega
theorem packing (m n p : Nat) (a : n+10*p=2662660000) (b : n≤112284480*m) :
    2662660000≤10*p+112284480*m ∧ (m≤23 → 8011696≤p) := by omega

-- audit
#print axioms density
#print axioms blocking
#print axioms packing
end Study477
