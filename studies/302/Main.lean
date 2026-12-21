import Std
namespace Study302
theorem cap (t r m : Nat) (l : 1≤t) (h : t≤7) (a : t+r=57)
 (b : m≤1+t*(t-1)) : m<r ∧ (t-1)*(t-1)<r := by
 have u := Nat.mul_le_mul h (show t-1≤6 by omega)
 have v := Nat.mul_le_mul (show t-1≤6 by omega) (show t-1≤6 by omega)
 omega
theorem inject (r k z : Nat) (p : k<r) (h : r*z≤k*z) : z=0 := by
 by_cases hn : z=0
 · exact hn
 have := Nat.mul_lt_mul_of_pos_right p (Nat.pos_of_ne_zero hn)
 omega
#print axioms cap
#print axioms inject
end Study302
