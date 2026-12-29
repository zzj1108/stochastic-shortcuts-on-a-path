import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S786
theorem ends :
    10*98^2 ≥ 28000+4374*7 ∧ 10*263^2 ≥ 28000+4374*35 ∧
    240*28^2 ≥ 28000+4374*35 ∧ 240*32^2 ≥ 28000+4374*42 ∧
    79^2 ≥ 2800+3024 ∧ 25*10 ≤ 36*7 := by decide
#print axioms ends
end S786
