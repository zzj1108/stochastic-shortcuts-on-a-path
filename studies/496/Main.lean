import Std
namespace Study496

theorem binaryCut (e a : Nat) (x : 57≤e) (y : e=4*a) : 60≤e := by omega
theorem exact (u v z : Nat) (x : 4*u+2*v=30) (y : u+v+z=28) :
    2*u+v=15 ∧ 13≤z := by omega
theorem project (e : Nat) (h : 7*60≤4*e) : 105≤e := by omega
theorem frequency (n b : Nat) (u : n+b=105) (w : 4*n+2*b=4*60) : n=15 := by omega

-- audit
#print axioms binaryCut
#print axioms exact
#print axioms project
#print axioms frequency
end Study496
