import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S715
theorem minimumCost (B k K q d : Nat) (r : k ≤ 28)
    (a : 2*q ≤ K) (b : d ≤ q)
    (p : 1740+K+(30-q)*(k-d) ≤ 2*B+2*k) :
    870 ≤ B ∧ (B=870 → q=k ∧ d=k ∧ K=2*q) := by
  by_cases h : q ≤ 27
  · have t := Nat.mul_le_mul_right (k-d) (show 3 ≤ 30-q by omega)
    omega
  by_cases u : q=28
  · rw [u] at p; omega
  · omega
#print axioms minimumCost
end S715
