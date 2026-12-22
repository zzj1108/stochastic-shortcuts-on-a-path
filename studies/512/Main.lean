import Std
namespace Study512

theorem squares : ∀ n : Fin 16, ∀ a : Fin 29, 2≤a.val →
    4*a.val+n.val^2=229 → a.val=15 ∨ a.val=27 := by decide
theorem rootLimit (n a : Nat) (e : n*n+4*a=229) : n≤15 := by
  by_cases h : n≤15
  · exact h
  · have l : 16≤n := by omega
    have u := Nat.mul_le_mul l l
    omega
theorem ranges (a b g k : Nat) (u : a+b=57) (s : g+k=57)
    (x : g≤a) (v : a≤28) : b≤k ∧ 29≤k := by omega

-- audit
#print axioms squares
#print axioms rootLimit
#print axioms ranges
end Study512
