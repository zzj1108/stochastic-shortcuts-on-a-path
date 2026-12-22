import Std
namespace Study482

theorem alternatives (x y z : Nat) (a : x≤y) (b : y≤z) (c : z≤56)
    (s : x+y+z=166) : (x=54 ∧ y=56 ∧ z=56) ∨ (x=55 ∧ y=55 ∧ z=56) := by omega
theorem three (k : Nat) (a : 41*k≤163) (b : 163≤55*k) : k=3 := by omega
theorem cutoff (m : Nat) (h : m≤3+3 ∨ 52≤m) : (7≤m ↔ 52≤m) := by omega
theorem clique (a b c n : Nat) (x : a≤3) (y : b≤3) (z : c≤3) (s : n+2=a+b+c) : n≤7 := by omega

-- audit
#print axioms alternatives
#print axioms three
#print axioms cutoff
#print axioms clique
end Study482
