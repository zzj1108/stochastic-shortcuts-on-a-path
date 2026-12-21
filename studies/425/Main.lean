import Std
namespace Study425

theorem propagate {X A : Type} (v : X → Nat → A) (D : A → Prop)
    (h : ∀ r i j, i ≠ j → D (v r i) → D (v r j) → ∀ k, D (v r k))
    (x y z : X) (a : D (v x 1)) (b : D (v x 0))
    (c : v z 3 = v x 1) (d : v z 0 = v x 0) (e : v y 0 = v x 1)
    (f : v y 1 = v z 1) : ∀ k, D (v y k) := by
  have q := h z 3 0 (by decide) (c.symm ▸ a) (d.symm ▸ b) 1
  exact h y 0 1 (by decide) (e.symm ▸ a) (f.symm ▸ q)
theorem equality (d : Nat) (a : 7 ≤ d) (b : 1+7*d ≤ 50) : d=7 ∧ 1+7*d=50 := by omega
theorem size : 5+5*5+5*4=50 ∧ 1+2+4=7 := by decide

-- audit
#print axioms propagate
#print axioms equality
#print axioms size
end Study425
