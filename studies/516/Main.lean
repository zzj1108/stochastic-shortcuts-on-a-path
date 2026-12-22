import Std
namespace Study516

theorem pair (x : Int) (a : -2≤100*(4+2*x)) : -2≤x := by omega
theorem test (c : Int) (a : 1≤c) (b : -9≤100*(2-4*c)) : False := by omega
theorem coupling (a b t : Int) (x : a=57) (y : b=57)
    (z : t=a+b) : t≠0 := by omega

-- audit
#print axioms pair
#print axioms test
#print axioms coupling
end Study516
