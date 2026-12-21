import Std
namespace Study458

theorem receive (r z : Nat) (h : 20*z≤5*(6+4*r)) : z≤r+1 := by omega
theorem count (a k t l d : Nat) (n : a+t+l=55) (out : 7*k≤a+t+l+d)
    (size : a≤3*k) (low : l≤d) :
    7*k≤55+d ∧ (d=0 → t≥34) ∧ (d=5 → t≥26) ∧ (d=10 → t≥18) ∧
    (d=15 → t≥10) ∧ (d=20 → t≥5) := by omega
theorem slack (a k t l d : Nat) (n : a+t+l=55) (out : 7*k≤a+t+l+d)
    (size : a≤3*k) (low : l≤d) (div : d%5=0) : 25≤d+t := by
  obtain ⟨_,a1,a2,a3,a4,a5⟩ := count a k t l d n out size low
  omega

-- audit
#print axioms receive
#print axioms count
#print axioms slack
end Study458
