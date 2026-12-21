import Std
namespace Study441

theorem patterns {α : Type} (x y z : α) (e : α → α → Prop)
    (a : x=y ∨ e x y) (b : y=z ∨ e y z) (c : z=x ∨ e z x)
    (tri : e x y → e y z → e z x → False) :
    (x=y ∧ y=z) ∨ (x=y ∧ y≠z) ∨ (y=z ∧ z≠x) ∨ (z=x ∧ x≠y) := by
  by_cases h : x=y
  · by_cases k : y=z
    · exact .inl ⟨h,k⟩
    · exact .inr (.inl ⟨h,k⟩)
  by_cases k : y=z
  · exact .inr (.inr (.inl ⟨k,fun t => h (k.trans t).symm⟩))
  exact .inr (.inr (.inr ⟨c.resolve_right (tri (a.resolve_left h) (b.resolve_left k)),h⟩))
theorem exclusive {α : Type} {x y z : α} (h : x=y) (k : y≠z) : y≠z ∧ z≠x :=
  ⟨k,fun t => k (h.symm.trans t.symm)⟩
theorem cap (f t r : Nat) (s : f+2*t+r=57) :
    (f=1 → t≤28) ∧ (f=3 → t≤27) := by omega

-- audit
#print axioms patterns
#print axioms exclusive
#print axioms cap
end Study441
