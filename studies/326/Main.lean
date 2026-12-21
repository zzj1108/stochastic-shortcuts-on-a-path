import Std
namespace Study326
theorem parity (f d h : Int) (a : 3*(2*f-d)=16-h) : (h-d)%2=0 := by omega
theorem rankSeven (r : Nat) (l : 3≤r) (u : 2*r≤7) : r=3 := by omega
theorem gram (n r t : Nat) (a : r≤n) (h : 2*r≤n+t) :
 (t=0 → r≤n/2) ∧ (n=4 → t=3 → r≤3) := by omega
#print axioms parity
#print axioms rankSeven
#print axioms gram
end Study326
