import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S840
theorem casesBound (u B m F : Nat) (p : 58 ≤ u) (e : u%2=0) (b : B%2=0)
    (x : u=58 → 1712 ≤ B ∧ 1624 ≤ m)
    (y : u=60 → 1668 ≤ B ∧ 1660 ≤ m)
    (z : 62 ≤ u → 3390 ≤ 2*B ∧ 3390 ≤ 2*m)
    (q : m ≤ 3*F) (r : F%2=0) :
    1668 ≤ B ∧ 1624 ≤ m ∧ (B < 1696 → u=60) ∧
    (m=B → 556 ≤ F ∧ (u=58 → 572 ≤ F) ∧ (62 ≤ u → 566 ≤ F)) := by omega
#print axioms casesBound
end S840
