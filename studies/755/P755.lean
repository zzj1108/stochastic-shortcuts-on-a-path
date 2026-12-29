import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S755
theorem coord (n b : Nat) (p : n%2=0) (q : b ≤ 1) (r : b ≤ n) :
    ∃ u : Nat, n=2*b+2*u := by
  exact ⟨n/2-b,by omega⟩
theorem exactSlack (c a k d u w : Nat) (p : c=2*k+2*u) (q : a=d+w) :
    2*k+d ≤ c+a ∧ (c+a=2*k+d ↔ u=0 ∧ w=0) := by omega
#print axioms coord
#print axioms exactSlack
end S755
