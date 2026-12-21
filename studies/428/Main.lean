import Std
namespace Study428

theorem missing (rows edges : Nat) (a : 39 ≤ rows) (b : rows ≤ 2*edges)
    (c : edges ≤ 21) : edges=20 ∨ edges=21 := by omega
theorem deficiency (a b c d e f g : Nat) (h : a+b+c+d+e+f+g=1) :
    (a=1 ∨ b=1 ∨ c=1 ∨ d=1 ∨ e=1 ∨ f=1 ∨ g=1) ∧
    (a=1 → b+c+d+e+f+g=0) := by omega
theorem classes : 30+630+2520+420+1680+840+120=6240 := by decide
theorem threshold (score : Nat) (a : 39 ≤ score) (b : score ≤ 34 ∨ score=42) :
    score=42 := by omega

-- audit
#print axioms missing
#print axioms deficiency
#print axioms classes
#print axioms threshold
end Study428
