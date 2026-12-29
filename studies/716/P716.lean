import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S716
theorem pairs : ∀ i j : Fin 14,
    let k := 2*(i.val+1)
    let l := 2*(j.val+1)
    k+l < 30 → 3480 < 3364+(58-2*k)*(58-2*l) := by decide +kernel
theorem contradiction (B q d K : Nat) (small : B ≤ 870)
    (a : 870 ≤ B) (b : B=870 → 0 < d ∧ K=2*q)
    (c : 0 < d → 2*q+26 ≤ K) : False := by omega
#print axioms pairs
#print axioms contradiction
end S716
