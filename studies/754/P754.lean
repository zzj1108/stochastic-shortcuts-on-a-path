import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S754
theorem interval : ∀ i : Fin 57, 2 ≤ i.val → 112 ≤ i.val*(58-i.val) := by decide +kernel
theorem price (v c t k r : Nat) (p : 2 ≤ v) (even : v%2=0) (a : t+r ≤ c) (b : v ≤ k+t)
    (j : v ≤ 56 → v*(58-v) ≤ c) : min 112 (58+r) ≤ c+k := by
  by_cases h : v ≤ 56
  · have x : 112 ≤ v*(58-v) := interval ⟨v,by omega⟩ p
    have y := j h
    omega
  · omega
#print axioms interval
#print axioms price
end S754
