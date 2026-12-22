import Std
namespace Study485

theorem mixed (a b t : Nat) (h : a+b+t=55) (l : t≤1)
    (x : a+53≤55) (y : b+53≤55) : False := by omega
theorem intersect (a b u v : Nat) (x : 54≤a) (y : 54≤b)
    (h : a+b=u+v) (z : u≤55) : 53≤v := by omega
theorem equalSides (a b : Nat) (n : a+b=112) (h : 55*a=55*b) : a=56 ∧ b=56 := by omega
theorem identify (x y : Nat) (a : x+y=56) (h : y=2) : x=54 := by omega

-- audit
#print axioms mixed
#print axioms intersect
#print axioms equalSides
#print axioms identify
end Study485
