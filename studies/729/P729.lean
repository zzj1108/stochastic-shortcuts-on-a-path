import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S729
theorem tree (q lost h : Nat) (p : 54 ≤ q) (r : lost ≤ 3)
    (b : 2*q ≤ h+2*lost+1) : 101 ≤ h := by omega
theorem short (u h B : Nat) (lo : 102 ≤ u)
    (a : u < 115 → 58*u ≤ 2*B)
    (b : 115 ≤ u → 101 ≤ h ∧ 54*h+2*u ≤ 2*B) :
    2842 ≤ B := by omega
#print axioms tree
#print axioms short
end S729
