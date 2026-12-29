import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S776
theorem charge (v c w : Nat) (e : v%2=0) (p : 0 < v) (l : 58 ≤ c)
    (a : v ≤ 56 → 112 ≤ c) (h : v+c ≤ 58+w) : 56 ≤ w := by omega
theorem total (n a b s : Nat) (h : 56*n ≤ 28*a+29*b)
    (t : a+b ≤ 4*s) : 56*n ≤ 116*s := by omega
#print axioms charge
#print axioms total
end S776
