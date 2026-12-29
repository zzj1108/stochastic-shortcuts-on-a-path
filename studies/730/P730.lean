import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S730
theorem assembly (u B : Nat)
    (a : u < 260 → 2842 ≤ B)
    (b : 260 ≤ u → u < 760 → 3714 ≤ 2*B)
    (c : 760 ≤ u → 1860 ≤ B) (p : B%2=0) : 1858 ≤ B := by omega
theorem count (P m B : Nat) (x : 1858 ≤ B) (y : B ≤ 30*P+m)
    (z : 116 ≤ P+m) :
    (P=0 → 1858 ≤ m) ∧ (m ≤ 4 → 112 ≤ P) ∧
    (m ≤ 57 → 61 ≤ P) := by omega
#print axioms assembly
#print axioms count
end S730
