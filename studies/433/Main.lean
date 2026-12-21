import Std
namespace Study433

theorem cancel {X Y : Type} (R : X → Y)
    (sur : ∀ y, ∃ x, R x = y) (b : Y → Y → Bool) (h : ∀ x y, b (R x) (R y)=false) :
    ∀ s t, b s t=false := by
  intro s t
  obtain ⟨x,rfl⟩ := sur s
  obtain ⟨y,rfl⟩ := sur t
  exact h x y
theorem sizes (w : Nat) (a : 57*w ≥ 3250 ∨ 1+57 ≤ w) : w ≥ 58 := by omega
theorem exterior (n u lost : Nat) (a : n ≤ 1249) (b : 2*3250 ≤ 19*u+2*n)
    (c : lost ≤ 58) : 211 ≤ u ∧ 56 ≤ u-lost := by omega

-- audit
#print axioms cancel
#print axioms sizes
#print axioms exterior
end Study433
