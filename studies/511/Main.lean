import Std
namespace Study511

theorem stars (k : Nat) (h : 56*k=3192) : k=57 := by omega
theorem dimension (m n x y : Nat) (a : m+1=n+x+y) (b : x=y) : m+1=n+2*x := by omega
theorem nonsquare (n : Nat) : n*n≠229 := by
  by_cases h : n≤15
  · have w := Nat.mul_le_mul h h
    omega
  · have a : 16≤n := by omega
    have w := Nat.mul_le_mul a a
    omega

-- audit
#print axioms stars
#print axioms dimension
#print axioms nonsquare
end Study511
