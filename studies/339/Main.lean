import Std
namespace Study339
theorem minor (r : Nat) (h : r+r≤3) : r≤1 := by omega
theorem trace (a : Nat) (l : a≤3) (h : (2*a)%3=0) : a=0 ∨ a=3 := by omega
theorem cycles (p m : Nat) (a : 17≤p) (b : 3≤m) (c : p*m≤57) : m=3 := by
 have t := Nat.mul_le_mul_right m a
 omega
#print axioms minor
#print axioms trace
#print axioms cycles
end Study339
