import Std
namespace Study422

theorem fixed {A : Type} (M : A → A → A) (h k v : A)
    (inj : ∀ a b, M a h = M b h → a=b) (q : M v h = M h k) :
    v=k ↔ M h k = M k h := by
  constructor
  · intro e
    rw [← q, e]
  · intro e
    exact inj _ _ (q.trans e)
theorem pairSym {A : Type} (M : A → A → A) (h k : A)
    (a : M h k ≠ M k h) : M k h ≠ M h k := Ne.symm a
theorem size (d s : Nat) (a : d < s) (b : 2 ≤ d) :
    3 ≤ s ∧ (s = 3 → d = 2) ∧ (3 ≤ d → 4 ≤ s) := by omega

-- audit
#print axioms fixed
#print axioms pairSym
#print axioms size
end Study422
