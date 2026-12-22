import Std
namespace Study476

theorem support (s k p o i : Nat) (a : i+6=6*k+4*p+o)
    (b : i≤3*s) : 6*k+4*p≤3*s+6 := by omega
theorem rigid (s k p o i : Nat) (a : i+6=6*k+4*p+o)
    (b : i≤3*s) (c : s+2=2*k) : i=3*s ∧ p=0 ∧ o=0 := by omega
theorem opposite (a b c d e f k : Nat)
    (h : a+b+c=k ∧ b+c+d=k ∧ c+d+e=k ∧ d+e+f=k) :
    a=d ∧ b=e ∧ c=f := by omega
theorem full (s : Nat) (a : 6*54≤3*s+6) : 106≤s := by omega

-- audit
#print axioms support
#print axioms rigid
#print axioms opposite
#print axioms full
end Study476
