import Std
namespace Study455

theorem inverse : ∀ x y : Fin 7, let a:=(2*x.val+7-y.val)%7; let b:=(2*y.val+7-x.val)%7
    (5*(2*a+b))%7=x.val ∧ (5*(a+2*b))%7=y.val := by decide
theorem closure : ∀ d : Fin 7, (5*d.val)%7=0 → d.val=0 := by decide
theorem exclusion (q : Nat) (h : 4≤q → ∃ d : Fin 7, d.val≠0 ∧ (5*d.val)%7=0) : q≤3 := by
  by_cases a : 4≤q
  · obtain ⟨d,b,c⟩ := h a
    exact False.elim (b (closure d c))
  · omega

-- audit
#print axioms inverse
#print axioms closure
#print axioms exclusion
end Study455
