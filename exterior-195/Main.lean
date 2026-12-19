import Std
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Exterior195
theorem noTrace (s : Nat → Int) (h : ∀ i, s (i+2) = 7*s i-s (i+1))
    (a : s 0 = 48) (b : s 1 = 0) (d : 11 ∣ s 11) : False := by
  have e : s 11 = -6703536 := by
    rw [show 11 = 9+2 from rfl, h 9]
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have h4 := h 4
    have h5 := h 5
    have h6 := h 6
    have h7 := h 7
    have h8 := h 8
    simp only [Nat.reduceAdd] at *
    omega
  omega
#print axioms noTrace
end Exterior195
