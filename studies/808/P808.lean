import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S808
theorem limit (c e a : Nat) (h : 3*c ≤ e) (u : e ≤ 15)
    (p : c=5 → e=15 → 2*a=5) : c ≤ 4 := by omega
theorem returns : ∀ a : Fin 6, a.val*2 ≠ 5 := by decide
#print axioms limit
#print axioms returns
end S808
