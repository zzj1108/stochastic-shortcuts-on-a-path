import Std
namespace Study532

theorem outside (k w t : Nat) (a : 46≤k) (b : w≤68)
    (p : k-2+1≤w) (c : t≤18+(w-(k-2)-1)) : t≤41 := by omega
theorem threshold (k d : Nat) (h : 46≤k) (p : k-3≤d) : 42≤d := by omega
theorem correction (c d t : Nat) (a : t≤7) (p : c≤d+2*t)
    (q : d≤c+2*t) (h : c≤20 ∨ 52≤c) : 36≤d ↔ 52≤c := by omega

-- audit
#print axioms outside
#print axioms threshold
#print axioms correction
end Study532
