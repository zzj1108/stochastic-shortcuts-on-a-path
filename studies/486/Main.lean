import Std
namespace Study486

theorem normGap (a b : Nat) (h : b=54*a) (e : 11664*a≤110*b) : a=0 := by omega
theorem strictGap : 108^2=11664 ∧ 110*54=5940 ∧ 5940<11664 := by decide
theorem cell (r c x y : Nat) (a : r≤1) (b : c≤1)
    (h : r+c+2*(x+y)=2) : r+x+y=1 ∧ c+x+y=1 := by omega
theorem correction (k : Nat) (h : 56*k=2*54+2*2) : k=2 := by omega

-- audit
#print axioms normGap
#print axioms strictGap
#print axioms cell
#print axioms correction
end Study486
