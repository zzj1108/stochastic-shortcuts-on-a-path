import Std
namespace Study385

theorem spectrum (a b : Nat) (dim : a+b=3135) (tr : 7*a=8*b) :
    a=1507+165 ∧ b=1298+165 := by omega

theorem invert (l a b old walk : Nat) (p : 2≤l)
    (x : walk=old+(6*l)*a) (y : walk=old+(6*l)*b) : a=b := by
  exact Nat.eq_of_mul_eq_mul_left (show 0<6*l by omega) (by omega)

theorem tail (u v : Nat) (a : 28<u) (b : 28<v) (sz : u+v≤56) : False := by omega

theorem displacement (j l k : Nat) (p : 1≤k) (small : j<3*l)
    (walk : 3*l*k≤j) : False := by
  have : 3*l*1≤3*l*k := Nat.mul_le_mul_left _ p
  omega

theorem types : 3*28=84 ∧ 28+28=56 ∧ (56-1)%2≠(2*(28-1))%2 := by decide

-- audit
#print axioms spectrum
#print axioms invert
#print axioms tail
#print axioms displacement
#print axioms types
end Study385
