import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S844
theorem light (k : Nat) (p : 0 < k) (q : k%2=0)
    (r : k ≤ 5-3 ∨ k/2 ≤ 1) : k=2 := by omega
theorem cycle (u w : Nat) (a : u ≤ 286) (b : 6 ≤ w → 309 ≤ u)
    (c : 5 ≤ w) (d : w=5 → 5*56 ≤ u+5) :
    w=5 ∧ 275 ≤ u := by omega
#print axioms light
#print axioms cycle
end S844
