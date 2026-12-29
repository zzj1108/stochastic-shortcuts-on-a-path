import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S731
theorem localCost (l n t I E : Nat)
    (f : I=if l=0 then 0 else 1)
    (h : l+2*n+E ≤ 2*t)
    (a : 0 < E → l+2*n+E+1 ≤ 2*t) :
    n+I ≤ t ∧ 2*(l-2)+E ≤ 4*(t-n-I) := by
  split at f <;> omega
#print axioms localCost
end S731
