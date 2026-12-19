import Std
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Exterior194
theorem component {V Z : Type} (s : V → Int) (cell : V → V → Prop)
    (n : Int) (b : Z → Int) (z₀ : Z) (hn : 0 < n)
    (flat : ∀ x y, cell x y → 448*s x-n = 448*s y-n)
    (kernel : ∀ z, 448*b z-8*n = 0) :
    (∀ x y, cell x y → s x = s y) ∧
    ∃ t : Int, 0 < t ∧ n=56*t ∧ ∀ z, b z=t := by
  constructor
  · intro x y h
    have := flat x y h
    omega
  · have := kernel z₀
    refine ⟨b z₀, by omega, by omega, ?_⟩
    intro z
    have := kernel z
    omega
#print axioms component
end Exterior194
