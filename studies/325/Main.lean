import Std
namespace Study325
theorem quota (p c r : Nat) (a : p+c+r=55) (b : 8*p+14*c+20*r=560) :
 c+2*r=20 ∧ c%2=0 ∧ r≤10 := by omega
theorem balance (a b q t e : Nat) (l : 2*q+2*e=20*a) (h : 2*t+2*e=20*b) :
 q+e=10*a ∧ t+e=10*b ∧ (a=7 → q≤21 → 49≤e ∧ e≤70) := by omega
#print axioms quota
#print axioms balance
end Study325
