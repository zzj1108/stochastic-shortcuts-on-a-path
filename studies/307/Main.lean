import Std
namespace Study307
theorem sat (t m : Nat) (l : 2≤t) (u : t≤8) (a : m≤t)
 (e : 56+t ≤ m+t*(t-1)) : t=8 ∧ m=8 := by
 have p := Nat.mul_le_mul u (show t-1≤7 by omega)
 by_cases h : t≤7
 · have q := Nat.mul_le_mul h (show t-1≤6 by omega)
   omega
 · omega
theorem impossible (x : Nat) (h : 7 ∣ x) (e : x=8) : False := by omega
#print axioms sat
#print axioms impossible
end Study307
