import Std
namespace Study481

theorem split (a b c m t : Nat) (e : a+b+c+m+t=1) :
    (a+b+c=1 → m=0 ∧ t=0) ∧ (a+b+c=0 → m+t=1) := by omega
theorem row (r c m : Nat) (h : m+r+c=1) : (m=1 ↔ r+c=0) := by omega
theorem order : 3+2*56+55+56*55=3250 ∧ 54+3=57 ∧ 56+1=57 := by decide

-- audit
#print axioms split
#print axioms row
#print axioms order
end Study481
