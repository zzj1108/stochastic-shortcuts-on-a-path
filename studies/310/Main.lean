import Std
namespace Study310
theorem energy (e a b x y : Int) (h : 56*e=a+b) (p : a≥x) (q : b≥y) :
 56*e≥x+y := by omega
theorem split (e : Nat) (h : 56*e≥(9-8)*9*28*(56-28)) : e≥126 := by omega
#print axioms energy
#print axioms split
end Study310
