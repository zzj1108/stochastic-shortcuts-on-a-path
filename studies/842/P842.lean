import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S842
theorem medium (u l N : Nat) (p : 165 ≤ u) (q : u ≤ 259)
    (r : 10*u ≤ 10*N+6*l)
    (a : u ≤ 220 → l=0 ∨ 114+2*l ≤ u ∨ l+328 ≤ 2*u ∨
      (218 ≤ u ∧ l+105 ≤ u))
    (b : 221 ≤ u → l+101 ≤ u) : 142 ≤ N := by omega
#print axioms medium
end S842
