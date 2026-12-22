import Std
namespace Study488

theorem four (n r : Nat) (u : 4*53≤n+r) (b : r≤6*8) (c : n≤163) : False := by omega
theorem uniqueClass (a b c d : Nat) (v : 52≤d) (w : d≤72)
    (x : 37≤a) (y : 37≤b) (z : c≤24) : 3*8+c<d ∧ d+1<a+b := by omega
theorem sizes (a b c : Nat) (h : a+b+c=163) (x : a≤55) (y : b≤55) (z : c≤55) :
    53≤a ∧ 53≤b ∧ 53≤c := by omega
theorem large (a b c : Nat) (h : a≤8 ∧ b≤8 ∧ c≤8) : a+b+c+1<26 := by omega

-- audit
#print axioms four
#print axioms uniqueClass
#print axioms sizes
#print axioms large
end Study488
