import Std
namespace Study335
theorem projection (d : Nat) (h : 2*d≤7+3) : d-3≤2 := by omega
theorem weight (w : Nat) (e : w%2=0) (h : w>0) (k : w≠2) : 4≤w := by omega
theorem sizes : 592+518+1+1=1112 ∧ (4^2-1)/3=5 := by decide
#print axioms projection
#print axioms weight
#print axioms sizes
end Study335
