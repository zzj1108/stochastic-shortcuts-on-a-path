import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S772
theorem internalMoment (q : Nat) (p : q%2=1) :
    3*(q-1) ≤ q*(q-1) := by
  by_cases h : 3 ≤ q
  · exact Nat.mul_le_mul_right _ h
  · rw [show q=1 by omega]; decide
theorem scan : ∀ i : Fin 1568, let s := i.val+58
    (3*3248+s*(s-58) ≤ 168*s ∨ 3250*3248 ≤ 50*s*(3250-s)) ∧
    (s=58 ∨ 3*3248+s*(s-58) < 168*s ∨ 3250*3248 < 50*s*(3250-s)) := by
  decide +kernel
#print axioms internalMoment
#print axioms scan
end S772
