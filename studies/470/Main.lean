import Std
namespace Study470

theorem robust (x y : Nat) (a : x≤2 ∨ x=54) (b : y≤x+24) (c : x≤y+24) :
    28≤y ↔ x=54 := by omega
theorem twice (n : Nat) (a : n≤4 ∨ 3192≤n+2*112) : 5≤n ↔ 2968≤n := by omega
theorem meet (a b c : Bool) (x : a || b) (y : b || c) (z : c || a) :
    (a && b) || (b && c) || (c && a) := by
  cases a <;> cases b <;> cases c <;> simp_all

-- audit
#print axioms robust
#print axioms twice
#print axioms meet
end Study470
