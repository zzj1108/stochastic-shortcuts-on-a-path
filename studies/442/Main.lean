import Std
namespace Study442

theorem separate {α : Type} (f g : α → α)
    (a : ∀ x y, f x=f y → x=y) (b : ∀ x y, g x=g y → x=y)
    (x y : α) (h : x≠y) : f x≠f y ∧ g (f x)≠g (f y) :=
  ⟨fun z => h (a x y z),fun z => h (a x y (b _ _ z))⟩
theorem disjoint {α : Type} (A B : α → Prop) (r : α)
    (u : ∀ x, A x → B x → x=r) (x y : α) (a : A x) (b : B y) (d : x≠r) :
    x≠y := by
  intro e
  subst y
  exact d (u x a b)
theorem conversion (h p q : Nat) (a : h=10*p) (b : h=10*q) : p=q := by omega

-- audit
#print axioms separate
#print axioms disjoint
#print axioms conversion
end Study442
