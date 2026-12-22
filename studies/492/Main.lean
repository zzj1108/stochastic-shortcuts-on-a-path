import Std
namespace Study492

theorem deficit (b : Nat) : 2*b≤b*b+b := by
  by_cases h : b=0
  · simp [h]
  have a := Nat.mul_le_mul_left b (show 1≤b by omega)
  omega
theorem diagonal (b q d : Int) (a : 163+2*b≤d)
    (h : q=947+25773-160*d) (p : 0≤q) : b≤2 ∧ q≤640-320*b := by omega
theorem offDiagonal (a b c d q : Int) (l : a≤2 ∧ b≤2) (u : -a-b≤c)
    (p : q=947+8036*d-160*c) (r : -640≤q) : 0≤d := by omega

-- audit
#print axioms deficit
#print axioms diagonal
#print axioms offDiagonal
end Study492
