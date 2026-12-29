import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S764
theorem charge (k d g A B : Nat) (p : g ≤ d) (i : g ≤ A)
    (e : 13*(d-g) ≤ B) (h : A+B ≤ k) :
    d+12*(d-g) ≤ k ∧ (k ≤ d+54 → d ≤ g+4) ∧
    (k ≤ d+54 → 12 ≤ d → 8 ≤ g) := by omega
#print axioms charge
end S764
