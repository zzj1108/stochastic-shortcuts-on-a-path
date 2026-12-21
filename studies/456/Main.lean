import Std
namespace Study456

theorem residue (r x y z : Nat) (h : r+x+2*y+3*z=10) :
    2≤2*r+2*x+y := by omega
theorem lower (a t l d u v s : Nat) (n : a+t+l=55) (c : l≤d)
    (b : s+4*a+2*u+2*v=6*(t+l)+4*d)
    (r : 4*l≤2*s+12*u+5*v+2*d) :
    1320≤60*t+82*d ∧ (d=15 → 2≤t) := by omega
theorem table (d t : Nat) (h : 1320≤60*t+82*d) :
    (d=0 → 22≤t) ∧ (d=5 → 16≤t) ∧ (d=10 → 9≤t) ∧ (d=15 → 2≤t) := by omega

-- audit
#print axioms residue
#print axioms lower
#print axioms table
end Study456
