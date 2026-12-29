import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S810
theorem apices : 3240-4*54=3024 ∧ 4 ≤ 2700 := by decide
theorem partitions :
    2700+7*2700*2699+6*2700*2699*2698+2700*2699*2698*2697=2700^4 := by decide
#print axioms apices
#print axioms partitions
end S810
