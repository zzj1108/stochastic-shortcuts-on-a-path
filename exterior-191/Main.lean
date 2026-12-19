import Std
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Exterior191
theorem matching {V I : Type} (E : V → V → Prop) (p : V → I)
    (sym : ∀ x y, E x y → E y x)
    (lift : V → I → V)
    (step : ∀ x i, E x (lift x i))
    (uniq : ∀ x y, E x y → lift x (p y) = y)
    (S : V → Prop) (closed : ∀ x y, S x → E x y → S y) :
    ∀ x i, lift (lift x i) (p x) = x ∧ (S (lift x i) ↔ S x) := by
  intro x i
  have a := step x i
  have b := sym _ _ a
  exact ⟨uniq _ _ b, fun h => closed _ _ h b, fun h => closed _ _ h a⟩
#print axioms matching
end Exterior191
