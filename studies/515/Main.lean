import Std
namespace Study515

theorem residual (s t : Nat) (x : 56*s+3080*t=3192) (h : 1≤t) : t=1 ∧ s=2 := by omega
theorem color {α : Type} (u v e : α) (x : e=u ∨ e=v) (y : e≠u) : e=v := x.resolve_left y
theorem collision {I A : Type} (f g : I → A) (i j : I) (x : i≠j)
    (a : f i=f j) (b : g i=g j)
    (unique : ∀ p q, f p=f q → g p=g q → p=q) : False := x (unique i j a b)

-- audit
#print axioms residual
#print axioms color
#print axioms collision
end Study515
