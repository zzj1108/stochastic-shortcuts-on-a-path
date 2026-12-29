import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S778
theorem cut (B s a t n : Nat) (e : B=1624+s) (h : B%2=0)
    (p : 3248 ≤ 5*t+18*s) (q : t ≤ 2*a+8*s)
    (r : 27*a ≤ 29*n) (u : 56*n ≤ 116*s) : 1666 ≤ B := by omega
theorem limit : 3248 ≤ 5*500+18*42 ∧ 500 ≤ 2*93+8*42 ∧
    27*93 ≤ 29*87 ∧ 56*87 ≤ 116*42 := by decide
#print axioms cut
#print axioms limit
end S778
