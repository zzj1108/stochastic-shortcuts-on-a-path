import Std
namespace Study414

theorem longReverse {X : Type} (p q : X → X) (l : ∀ x, q (p x) = x)
    (r : ∀ x, p (q x) = x) (a : X) : p (p a) ≠ a ↔ q (q a) ≠ a := by
  constructor
  · intro h e
    have k := congrArg p e
    rw [r] at k
    have w := congrArg p k
    rw [r] at w
    exact h w.symm
  · intro h e
    have k := congrArg q e
    rw [l] at k
    have w := congrArg q k
    rw [l] at w
    exact h w.symm

theorem choices (t : Nat) (a : 3 ≤ t) (b : t < 6) (c : t ≠ 5) : t = 3 ∨ t = 4 := by omega

theorem matching (internal crossing : Nat) (h : 2*internal + crossing = 3) :
    0 < crossing := by omega

theorem size (k t : Nat) (h : k = 6*t) (a : t = 3 ∨ t = 4) :
    k = 18 ∨ k = 24 := by omega

-- audit
#print axioms longReverse
#print axioms choices
#print axioms matching
#print axioms size
end Study414
