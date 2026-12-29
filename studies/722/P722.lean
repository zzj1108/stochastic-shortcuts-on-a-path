import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S722
theorem price : ∀ w : Fin 58, 30 ≤ w.val →
    2460 ≤ w.val*(112-w.val) := by decide +kernel
theorem covers (k l q r a : Nat) (x : 58 ≤ k+r)
    (y : 58 ≤ l+q) :
    (58 ≤ k+q ∨ 58 ≤ l+r) ∧ (a < k ∨ 58-a ≤ r) := by omega
#print axioms price
#print axioms covers
end S722
