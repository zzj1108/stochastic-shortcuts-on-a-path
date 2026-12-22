import Std
namespace Study537

theorem same (a b c : Nat) (h : a+b+c+1=1) :
    a=0 ∧ b=0 ∧ c=0 := by omega
theorem cycle (n m : Nat) (a : n≥3) (b : n+m=5)
    (p : m=0 ∨ 3≤m) : n=5 ∧ m=0 := by omega
theorem sizes : 5+275+2970=3250 ∧ 2+55=57 ∧
    1+2+54=57 ∧ 5+52=57 ∧ 1+55=56 := by decide

-- audit
#print axioms same
#print axioms cycle
#print axioms sizes
end Study537
