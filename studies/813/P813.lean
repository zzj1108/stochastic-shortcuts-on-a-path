import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S813
theorem packing (n r I a b c d F : Nat) (p : I+a+b+c+d=F)
    (q : 20*n ≤ r+I+b+2*c+3*d) :
    20*n+2*I+3*a+2*b+c ≤ r+3*F ∧ (c+d=0 → 20*n ≤ r+F) := by omega
theorem ceilThird (F : Nat) (a : F%2=0) (p : 20 ≤ 3*F) : 8 ≤ F := by omega
#print axioms packing
#print axioms ceilThird
end S813
