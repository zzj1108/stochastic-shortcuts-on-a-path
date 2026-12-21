import Std
namespace Study309
theorem counts (u v a b k t : Nat) (n : k+a+b=55*t)
 (h : u+a+k=1672) (j : v+b+k=1463) :
 u+55*t=1672+b ∧ v+55*t=1463+a := by omega
theorem full (u v : Nat) (n : u+v=57*55) (h : 7*u=8*v) :
 u=1672 ∧ v=1463 := by omega
#print axioms counts
#print axioms full
end Study309
