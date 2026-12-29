import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S744
theorem price (c r t : Nat) (u : r ≤ 3*t+c) (a : 0 < r → c=0 → 4 ≤ t) :
    (if 0 < r then 12 else 0)+(if 22 ≤ r then 12 else 0)+
    (if 22 ≤ r ∧ 0 < c then 6 else 0) ≤
    3*t+(if 0 < c then 12 else 0)+(c-4) := by
  repeat' first | split | omega
theorem total (s j z P d a L : Nat) (h : 1077 ≤ s+j)
    (e : a ≤ d) (u : L ≤ 4*(d-a))
    (p : 12*(s+j)+6*z ≤ 30*P+12*a+L) :
    3*2154+3*z+4*(d-a) ≤ 3*(5*P+2*d) ∧ 2154 ≤ 5*P+2*d ∧
    (d=0 → 431 ≤ P) := by omega
#print axioms price
#print axioms total
end S744
