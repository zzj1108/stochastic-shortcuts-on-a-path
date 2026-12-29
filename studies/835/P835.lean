import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S835
theorem rows (a b B s n : Nat) (p : B ≤ 1666)
    (q : 3*a+4*b=60) (r : B+a=1680+s)
    (t : 54*n ≤ 232*s) (v : b=0 → 54*n ≤ 116*s) :
    ((a=16 ∧ b=3 ∧ s ≤ 2) ∨ (a=20 ∧ b=0 ∧ s ≤ 6)) ∧ n ≤ 12 := by omega
theorem partner (s n k : Nat) (a : s ≤ 6) (b : n ≤ 12)
    (c : k ≤ 4+2*s) (f : 2 < s → k ≤ 2+2*s) (d : 27+1 ≤ n+k) : False := by omega
#print axioms rows
#print axioms partner
end S835
