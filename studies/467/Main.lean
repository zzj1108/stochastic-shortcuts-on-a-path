import Std
namespace Study467

theorem quadratic (s y : Int) :
    (s-y)-(2*y-114*s)=3*(s-y)+112*s ∧
    2*(2*y-114*s)-114*(s-y)=3*(2*y-114*s)+112*y := by omega
theorem reversal (a b y : Int) : (b-y)-(a-y)= -(a-b) := by omega
theorem sizes : 92625-3250+1=89376 ∧ 89376+2*89375=268126 ∧
    5180501-268126=4912375 ∧ 3^2+4*112=457 := by decide

-- audit
#print axioms quadratic
#print axioms reversal
#print axioms sizes
end Study467
