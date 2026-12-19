import Std
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Exterior189
theorem lift {I : Type} (s : I → Int) :
    (∀ i, 7 ∣ s i) ↔ ∃ z : I → Int, ∀ i, s i = 7*z i := by
  constructor
  · intro h
    exact ⟨fun i => Classical.choose (h i), fun i => Classical.choose_spec (h i)⟩
  · rintro ⟨z,h⟩ i
    exact ⟨z i,h i⟩
theorem unitGap {I : Type} (s : I → Int) (i : I) (h : s i = 1) :
    ¬ ∃ z : I → Int, ∀ j, s j = 7*z j := by
  rintro ⟨z,hz⟩
  have := hz i
  omega
#print axioms lift
#print axioms unitGap
end Exterior189
