import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S696
theorem position (k a i e pairs u : Nat)
    (odd : 57*k ≤ a+pairs)
    (paths : pairs+2*e+k ≤ k*k)
    (inter : i ≤ 2*e) (union : 1+a+k ≤ u+i) :
    1+59*k ≤ u+k*k := by omega
theorem gap : ∀ n : Fin 30, let k := 2*n.val
    (0 < k → k < 58 → 115+k*k ≤ 1+59*k) ∧
    (2 < k → k < 58 → 169+k*k ≤ 1+59*k) ∧
    (4 ≤ k → k < 56 → 221+k*k ≤ 1+59*k) ∧
    (6 ≤ k → k < 54 → 319+k*k ≤ 1+59*k) ∧
    (8 ≤ k → k ≤ 18 → 409+k*k ≤ 1+59*k) := by decide +kernel
theorem alternatives (k u : Nat) (p : 0 < k) (q : k%2=0)
    (h : 1+59*k ≤ u+k*k) :
    (u < 115 → 58 ≤ k) ∧ (u < 169 → k=2 ∨ 58 ≤ k) ∧
    (u < 221 → k=2 ∨ 56 ≤ k) ∧ (u < 319 → k ≤ 4 ∨ 54 ≤ k) ∧
    (u < 409 → k ≤ 6 ∨ 18 < k) := by
  by_cases b : k < 58
  · have a := gap ⟨k/2, by omega⟩
    dsimp only at a
    rw [show 2*(k/2)=k by omega] at a
    omega
  · omega
#print axioms position
#print axioms gap
#print axioms alternatives
end S696
