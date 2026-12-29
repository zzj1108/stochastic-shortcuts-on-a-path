import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S733
theorem flow (x : Int) : x+x=2*x ∧ x+(-x)=0 := by omega
theorem sharp (m : Nat) (h : 2 ≤ m) :
    4*m-4=4*(7*m-(1+6*m)) ∧ 1+6*m < 7*m := by omega
#print axioms flow
#print axioms sharp
end S733
