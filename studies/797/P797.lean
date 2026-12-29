import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S797
theorem total (P d a z U F : Nat) (f : 4532 ≤ F) (h : a ≤ d)
    (u : U ≤ 4*(d-a)) (p : 3*F+6*z ≤ 30*P+12*a+U) :
    3*2266+3*z+4*(d-a) ≤ 3*(5*P+2*d) ∧ 2266 ≤ 5*P+2*d ∧
    (d=0 → 454 ≤ P) ∧ (5*P+2*d=2266 → z=0 ∧ a=d) := by omega
theorem tables (P d m b : Nat) (l : 2229 ≤ b)
    (h : 2*b+m ≤ 30*P+2*d) : 4458+m ≤ 30*P+2*d := by omega
#print axioms total
#print axioms tables
end S797
