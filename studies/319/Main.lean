import Std
namespace Study319
theorem balance (b f d : Int) (hd : 0≤d) (h : 256=4*(56-b)+12*f+6*b-6*d) :
 b%3=1 ∧ (b=1 → d≥1) := by omega
theorem endpoint (s : Nat) (h : s≥21) (j : s=5) : False := by omega
theorem rangeB (b : Nat) (u : b≤56) (h : b%3=1)
 (a : b≠1) (c : 56-b≠1) : 4≤b ∧ b≤52 := by omega
#print axioms balance
#print axioms endpoint
#print axioms rangeB
end Study319
