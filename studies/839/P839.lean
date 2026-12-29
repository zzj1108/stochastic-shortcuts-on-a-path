import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S839
theorem shortCut (B s t a x y z : Nat) (p : B=1624+s)
    (q : 3248 ≤ 4*t+10*s) (r : s ≤ 87 → a ≤ 14)
    (u : t ≤ 2*a+x+y+z) (v : x ≤ 2*s) (w : y ≤ 2*s)
    (h : 2*z ≤ 5*s) : 1712 ≤ B := by omega
#print axioms shortCut
end S839
