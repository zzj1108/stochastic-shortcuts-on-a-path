import Std
namespace Smith
theorem values :
    1+3*1330-(4+3*399-6)=2796 ∧ 1120-(399-2*84)=889 ∧
    2*50=100 ∧ 25*42=21*50 := by decide
theorem classify (a b c r : Nat) (odd : r=1120+399)
   (count : a+b+c+r+399=2850) (valuation : a+2*b+3*c=2796) :
   a=0 ∧ b=0 ∧ c=932 ∧ c-889=43 := by omega
theorem exponent (s t : Int) (sum : 8*s=400*t) : 25*(s-8*t)=50*(21*t) := by omega
#print axioms values
#print axioms classify
#print axioms exponent
end Smith
