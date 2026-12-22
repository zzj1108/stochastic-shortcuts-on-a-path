import Std
namespace Study525

theorem coverage (m : Nat) (h : 3136+2*m+2=3250) :
    m=56 ∧ 1+57+57*m=3250 := by omega
theorem multiplicities (r s : Nat) (n : 1+110+r+s=3136)
    (t : 55+7*r=110+8*s) : r=1617 ∧ s=1408 := by omega
theorem endpoint (t : Int) (h : t=7 ∨ t= -8 ∨ t= -1) :
    t*t+t≤56 ∧ (t≠ -1 → t*t+t=56) := by
  rcases h with h|h|h <;> subst t <;> decide

-- audit
#print axioms coverage
#print axioms multiplicities
#print axioms endpoint
end Study525
