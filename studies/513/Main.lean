import Std
namespace Study513

theorem cap (m p q : Nat) (a : 29*q≤m)
    (s : (15*p=m ∧ 42*q=m) ∨ (27*p=m ∧ 30*q=m) ∨ p=q) :
    (15*p=m ∧ 42*q=m → 837*q+351*(p-q)≤35*m) ∧
    (27*p=m ∧ 30*q=m → 837*q+165*(p-q)≤35*m) ∧
    (p=q → 837*q≤35*m) := by
  rcases s with h|h|h <;> omega
theorem costs : 42*16+15*11=837 ∧ 229<16^2 ∧ 229-4*29<11^2 := by decide
theorem force (t : Int) (x : t-1695=40*3192) (y : t≤35*3192) : False := by omega

-- audit
#print axioms cap
#print axioms costs
#print axioms force
end Study513
