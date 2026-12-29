import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S807
theorem uniqueUse (a b l : Nat) (h : a+b=l) (u : l ≤ a) :
    b=0 ∧ l=a := by omega
theorem cap (r c : Nat) (h : 3*c ≤ r) (u : r ≤ 15) :
    c ≤ 5 ∧ (c=5 → r=15) := by omega
theorem exclude : 30-6-3=21 ∧ 10*(7-3)=40 := by decide
#print axioms uniqueUse
#print axioms cap
#print axioms exclude
end S807
