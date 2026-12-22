import Std
namespace Study507

theorem sizes : 57*56=3192 ∧ 57+3192=56*56+56+57 ∧ 1+57+3192=3250 := by decide
theorem counts (a b : Nat) (x : a+b=3135) (t : 7*a=8*b) :
    a=1672 ∧ b=1463 := by omega
theorem walk (d a c : Nat) (x : d+a+c=1) :
    (d=1 → a+c=0) ∧ (a=1 → c=0) ∧ c≤1 := by omega

-- audit
#print axioms sizes
#print axioms counts
#print axioms walk
end Study507
