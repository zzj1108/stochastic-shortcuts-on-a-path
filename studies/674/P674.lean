import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S674
theorem rankCeiling (s t b r : Nat)
    (inc : s ≤ b) (core : t ≤ s+73)
    (cross : 12*r+s ≤ 12*t+2*b) :
    12*r ≤ 11*s+876+2*b ∧ 12*r ≤ 13*b+876 := by omega
theorem gap (s t b r : Nat) (inc : s ≤ b) (cap : b ≤ 1065)
    (core : t ≤ s+73) (cross : 12*r+s ≤ 12*t+2*b)
    (spectrum : 1227 ≤ r) : False := by
  have h := rankCeiling s t b r inc core cross
  omega
theorem conditional (P m d b : Nat) (cover : 2*b ≤ 30*P+2*d)
    (floorB : 1066 ≤ b) (odd : m ≤ d) (unit : m ≤ 30*P) :
    1066 ≤ 15*P+d ∧ m ≤ min d (30*P) := by omega
theorem tight (P d b : Nat) (cover : 2*b ≤ 30*P+2*d)
    (floorB : 1066 ≤ b) (cap : 15*P+d=1066) :
    b=1066 ∧ 2*b=30*P+2*d := by omega
#print axioms rankCeiling
#print axioms gap
#print axioms conditional
#print axioms tight
end S674
