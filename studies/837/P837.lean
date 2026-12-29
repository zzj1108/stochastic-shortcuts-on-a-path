import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S837
theorem bias (f B c a s t : Nat) (p : B=1624+s)
    (q : 2*a+c ≤ 2*s) (r : 3248 ≤ t+2*f+c)
    (u : 4*f+c ≤ 3*B+a) :
    3248 ≤ 4*t+8*s+c ∧ 3248 ≤ 4*t+10*s := by omega
#print axioms bias
end S837
