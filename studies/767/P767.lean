import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S767
theorem mixed (d g k U Q : Nat) (h : g ≤ d)
    (a : d+12*(d-g) ≤ k) (p : 30*g ≤ Q+240)
    (q : 16 ≤ d ∨ (d=12 ∧ 132 ≤ U) ∨ (d=14 ∧ 98 ≤ U)) :
    432 ≤ 6*(2*k+U)+Q := by omega
theorem combine (x y i j L R Q : Nat) (a : 72*x ≤ i)
    (b : 432*y ≤ 6*(2*j+L)+Q) (c : i+j ≤ R) (d : j+L ≤ R) :
    432*(x+y) ≤ 12*R+Q := by omega
#print axioms mixed
#print axioms combine
end S767
