import Std
namespace Study480

theorem excess (p z a b c e f g : Nat) (u : 10*p+e+f+g≤z)
    (x : a≤10*p+e) (y : b≤a+f) (v : c≤b+g) :
    a≤z ∧ b≤z ∧ c≤z := by omega
theorem four (p z a b c r : Nat) (h : r=10*p+a+b+c)
    (x : a≤540*p) (y : b≤54*a) (v : c≤54*b)
    (s : a≤z ∧ b≤z ∧ c≤z) :
    r≤1604350*p ∧ r≤29710*p+z ∧ r≤550*p+2*z ∧ r≤10*p+3*z := by omega
theorem injective (r p z : Nat) (x : r≤10*p+3*z) (y : z=10*p) : r≤40*p := by omega
theorem zeroCase (w m p r : Nat) (x : w+4*m+r=2662660000)
    (a : 10*p≤r) (b : r≤1604350*p) :
    (p=0 ↔ w+4*m=2662660000) := by omega

-- audit
#print axioms excess
#print axioms four
#print axioms injective
#print axioms zeroCase
end Study480
