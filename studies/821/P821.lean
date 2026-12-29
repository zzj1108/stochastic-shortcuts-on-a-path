import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S821
theorem charge (v c t b k d : Nat) (a : v ≤ t+b)
    (p : 0 < v → v ≤ 56 → 112 ≤ c) (e : v%2=0) :
    (0 < v → 58 ≤ c → 114 ≤ c+t+b) ∧
    (58 ≤ v → 2*k ≤ c → 2*k+58 ≤ c+t+b) ∧
    (2*k ≤ c → d ≤ t → t=b → 2*(k+d) ≤ c+t+b) := by omega
#print axioms charge
end S821
