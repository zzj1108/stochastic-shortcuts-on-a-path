import Std
namespace Study487

theorem minima (c s : Nat) (a : s≤2) (b : c+s=56 ∨ c+s=6) :
    (c=54 ∨ c=4 ↔ s=2) ∧ (c=54 ∨ c=55 ∨ c=56 ∨ c=4 ∨ c=5 ∨ c=6) := by omega
theorem split (n p : Nat) (h : 2*n+2*p=3080) : n+p=1540 ∧ (p=0 ↔ n=1540) := by omega
theorem globalCount (s t p : Nat) (a : s+t=5187000*1540) (b : s=30*p) :
    t+30*p=7987980000 := by omega

-- audit
#print axioms minima
#print axioms split
#print axioms globalCount
end Study487
