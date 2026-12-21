import Std
namespace Study328
theorem minority (k r : Nat) (l : 1≤k) (u : k≤3) (e : k+r≤7)
 (a : k=1 → r=9) (b : k=2 → 6≤r) (c : k=3 → r=3 ∨ 6≤r) :
 k=3 ∧ r=3 := by omega
theorem imageRank (r : Nat) (l : 3≤r) (h : r≤4)
 (e : r=4 → (3:Nat)=4) : r=3 := by omega
#print axioms minority
#print axioms imageRank
end Study328
