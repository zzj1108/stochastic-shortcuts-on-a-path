import Std
namespace Study333
theorem size : 2880+5040=7920 ∧ 1+8=9 := by decide
theorem prune (left needed chosen : Nat) (a : left<needed)
 (b : chosen≤left) : chosen<needed := by omega
theorem partner (n : Nat) (a : n+1=9) : n=8 := by omega
#print axioms size
#print axioms prune
#print axioms partner
end Study333
