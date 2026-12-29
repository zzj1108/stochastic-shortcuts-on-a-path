import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S841
theorem path (u v l j : Nat) (a : 165 ≤ v)
    (p : (166 ≤ u ∧ l+v ≤ u+3) ∨
      (j+v ≤ u ∧ l+v ≤ u+2+j)) :
    l+328 ≤ 2*u := by omega
#print axioms path
end S841
