import Std
namespace Study406

theorem deficit (f d r : Nat) (sum : f+d=55) (hits : f+r=55)
    (move : d≠1) : d=r ∧ f≠54 := by omega
theorem count (L : List Nat) (inc : Nat) (sum : L.sum=inc+inc) :
    L.sum%2=0 ∧ L.sum=2*inc := by omega
theorem correction (s p : Nat) (h : p=(s+5)%2) : p+s%2=1 := by omega
theorem pinned (d p : Nat) (bound : d=0 → p=1) (odd : p=0) (gap : d≠1) :
    2≤d := by
  by_cases h : d=0
  · have := bound h
    omega
  · omega

-- audit
#print axioms deficit
#print axioms count
#print axioms correction
#print axioms pinned
end Study406
