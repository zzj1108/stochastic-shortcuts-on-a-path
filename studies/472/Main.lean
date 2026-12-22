import Std
namespace Study472

theorem capacity (u v a b : Nat) (x : 2*u+a=54) (y : 2*v+b=54) :
    u+v≤54 ∧ (u+v=54 ↔ a+b=0) := by omega
theorem gap (u v a b : Nat) (x : 2*u+a=54) (y : 2*v+b=54)
    (e : a=0 ∨ 3≤a) (f : b=0 ∨ 3≤b) :
    u+v=54 ∨ u+v≤52 := by omega
theorem vertices (k : Nat) (b : k≤54) : 6*k≤324 := by omega

-- audit
#print axioms capacity
#print axioms gap
#print axioms vertices
end Study472
