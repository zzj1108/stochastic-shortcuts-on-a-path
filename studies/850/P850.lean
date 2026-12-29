import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S850
theorem alternatives (B m d J C F W : Nat) (p : m=B)
    (a : 0 < B → 1296 ≤ B) (b : B=0 → 2229 ≤ d)
    (x : 3*F=m+2*J) (y : 2*d+2*C ≤ 3*W+m)
    (z : F ≤ W) :
    432 ≤ W ∧
    (0 < B → 432 ≤ F ∧ (F=432 → B=1296 ∧ J=0)) ∧
    (B=0 → 1486 ≤ W ∧ (W=1486 → C=0 ∧ d=2229)) := by omega
theorem pairFree (J n : Nat) (p : J=0) (q : n/2 ≤ J) : n ≤ 1 := by omega
#print axioms alternatives
#print axioms pairFree
end S850
