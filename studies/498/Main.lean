import Std
namespace Study498

theorem single : 3080*8225118=25333363440 ∧
    6*(8225118-54*5778+54^3/3)=47793564 := by decide
theorem double : 25333363440-2*47793564+6*54^2=25237793808 ∧
    2*107^2>17496 ∧ 6*(2*2759+50^2-108)>17496 := by decide
theorem detect (s : Nat) (a : s=52 ∨ s=53 ∨ s=54) :
    (6*s*s=17496 ↔ s=54) := by
  rcases a with h|h|h <;> subst s <;> decide

-- audit
#print axioms single
#print axioms double
#print axioms detect
end Study498
