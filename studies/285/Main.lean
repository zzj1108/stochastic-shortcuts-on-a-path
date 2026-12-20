import Std
namespace Stabilizer
theorem factors : 7^6*(7^2-1)*(7^3-1)*(7^4-1) = 2^10*3^4*5^2*7^6*19 := by decide
theorem smallOrder (r : Nat) (h : r*r+1=28 ∨ r*r+1=163) : False := by
  rcases h with h|h
  · by_cases k : r≤5
    · have := Nat.mul_le_mul k k; omega
    · have := Nat.mul_le_mul (show 6≤r by omega) (show 6≤r by omega); omega
  · by_cases k : r≤12
    · have := Nat.mul_le_mul k k; omega
    · have := Nat.mul_le_mul (show 13≤r by omega) (show 13≤r by omega); omega
theorem trace (a b : Int) (h : a=b) (i : a+b=64) : 8-a≠0 := by omega
theorem disjoint (n a b u v : Nat) (x : a*u=n) (y : b*v=n)
    (p : 2≤u) (q : 2≤v) (z : 2*n+1≤n+a+b) : False := by
  have := Nat.mul_le_mul_left a p
  have := Nat.mul_le_mul_left b q
  omega
theorem orbit (g s k : Nat) (h : s*k=g) (b : s≤25) : 2*g≤25*(2*k) := by
  have := Nat.mul_le_mul_right k b
  omega
#print axioms factors
#print axioms smallOrder
#print axioms trace
#print axioms disjoint
#print axioms orbit
end Stabilizer
