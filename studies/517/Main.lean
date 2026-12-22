import Std
namespace Study517

theorem merge (a b : Nat) : 1+a+b≤(1+a)*(1+b) := by
  rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul]
  omega
theorem path (n : Nat) : 2*(n+2)-(n+1)=n+3 := by omega
theorem fork (c : Nat) : 2*(c+1)+2*(c+1)+4=4*(c+1)+4 := by omega
theorem small (c : Nat) (x : 2≤c ∧ c≤4) :
    1≤5-c ∧ 5-c≤3 ∧ 3*(c+1)+2*(c+1)+6=6*(c+1)+(5-c) := by omega

-- audit
#print axioms merge
#print axioms path
#print axioms fork
#print axioms small
end Study517
