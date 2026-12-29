import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S775
theorem pressure (t f B s : Nat) (p : B=1624+s)
    (a : 3248 ≤ t+2*f+2*s) (h : f ≤ 4*(B-f)) (l : f ≤ B) :
    3248 ≤ 5*t+18*s := by omega
#print axioms pressure
end S775
