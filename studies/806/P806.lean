import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S806
theorem count : (4+2*3)^5=100000 ∧ (4+3)^5=16807 := by decide
theorem profile (h m : Nat) (p : h+m=5) :
    3*h+2*m=10+h ∧ h+2*m=10-h ∧
    3*h+2*m+(h+2*m)=20 := by omega
#print axioms count
#print axioms profile
end S806
