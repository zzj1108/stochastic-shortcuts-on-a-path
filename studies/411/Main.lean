import Std
namespace Study411

theorem transport {X Y : Type} (p : X → X) (q : Y → Y) (f : X → Y)
    (inj : ∀ a b, f a = f b → a = b) (h : ∀ a, f (p a) = q (f a)) (x : X) :
    q (q (f x)) ≠ f x ↔ p (p x) ≠ x := by
  rw [← h, ← h]
  exact ⟨fun n e => n (congrArg f e), fun n e => n (inj _ _ e)⟩

theorem projection (m b u w : Nat) (a : 6 ≤ b) (i : b ≤ u) (j : u ≤ w)
    (k : w ≤ m * u) : 6 ≤ u ∧ 6 ≤ w ∧ 0 < m := by
  by_cases e : m = 0
  · simp [e] at k
    omega
  · omega

theorem layers (r d n s : Nat) (a : r + 1 ≤ d) (b : 1 + d + s ≤ n)
    (c : 4 * d ≤ s) : (4 ≤ r → 26 ≤ n) ∧ (6 ≤ r → 6 * d ≤ s → 50 ≤ n) := by
  omega

-- audit
#print axioms transport
#print axioms projection
#print axioms layers
end Study411
