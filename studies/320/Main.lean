import Std
namespace Study320
theorem edge (b : Int) (h : b%3=1) (l : 4≤b) (u : b≤52) :
 (55-2*b-2)%3=0 ∧ 3≤55-b ∧ 55-b≤51 ∧ 6≤b+2 ∧ b+2≤54 := by omega
theorem rankRange (r : Nat) (l : 56≤2^r) (u : 2*(r+1)≤57) :
 6≤r ∧ r≤27 := by
 have h : 6≤r := by
   apply Classical.byContradiction
   intro h
   have e : 2^r≤(2:Nat)^5 := Nat.pow_le_pow_right (by decide) (by omega)
   omega
 omega
#print axioms edge
#print axioms rankRange
end Study320
