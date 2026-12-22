import Std
namespace Study466

theorem kernel (a b y : Int) (x : 55*a+y=0) (z : 55*b+y=0)
    (q : a+b+3134*y=0) : a=0 ∧ b=0 ∧ y=0 := by omega
theorem gap : 55*3134-2=172368 ∧ 56^2-2=3134 := by decide
theorem diagonal (a b c : Int) (h : a=0) (j : b=0) (l : c=0) :
    56*a+b-c=0 := by omega

-- audit
#print axioms kernel
#print axioms gap
#print axioms diagonal
end Study466
