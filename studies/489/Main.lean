import Std
namespace Study489

theorem gram : 2*(55-1)=108 ∧ 2*(55+1)=112 := by decide
theorem rest (a b : Nat) (d : a+b+1+55+55+54=3080)
    (t : 54+7*a=110+54+8*b) : a=1562 ∧ b=1353 := by omega
def gap (x : Int) := 53-x-x*x
theorem transform : gap (-2)=51 ∧ gap 0=53 ∧ gap (-1)=53 ∧
    gap 7= -3 ∧ gap (-8)= -3 ∧ gap 54+3080=163 := by decide

-- audit
#print axioms gram
#print axioms rest
#print axioms transform
end Study489
