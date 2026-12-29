import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S782
theorem multiply (t : Int) :
    (t-7)*(t*t*t+7*(t*t)-120*t-456)=t*t*t*t-169*(t*t)+384*t+3192 := by
  simp only [Int.sub_mul,Int.mul_sub,Int.mul_add,Int.add_mul,Int.mul_assoc,Int.mul_left_comm t 7,Int.mul_left_comm t 120]
  omega
theorem remaining (k h a : Nat) (p : 2*k+h+a=1520) :
    a=1520-2*k-h ∧ 2*k+h ≤ 1520 := by omega
#print axioms multiply
#print axioms remaining
end S782
