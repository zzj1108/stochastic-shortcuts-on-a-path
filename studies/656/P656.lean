import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S656
theorem transfer (p z u : Nat) (tot : u ≤ 10*p+z)
    (h : p+z ≤ 101) : u ≤ 1010 := by omega

theorem heavy (p z u : Nat) (h : u ≥ 102)
    (b : 10*(u-z) ≤ 10*p) : 102 ≤ p+z := by omega

theorem forestA (p z u h : Nat) (a : u ≥ 115)
    (b : 105 ≤ h+z)
    (c : 4*(u-z)+6*h ≤ 10*p) : 109 ≤ p+z := by omega

theorem forestB (p z u h : Nat) (a : u ≥ 217)
    (b : 101 ≤ h+z)
    (c : 4*(u-z)+5*h ≤ 10*p) : 138 ≤ p+z := by omega

theorem lowerMid (p z u : Nat) (a : u ≥ 260)
    (b : 4*(u-z) ≤ 10*p) : 104 ≤ p+z := by omega

theorem large (p z u w : Nat) (h : u ≥ 313)
    (j : u ≤ 374 → w ≤ 7) (k : w ≤ 69)
    (c : 12*(u-z-w) ≤ 36*p) :
    306 ≤ 3*p+z := by omega

theorem total (p z u : Nat) (h : p+z ≤ 101)
    (small : u ≤ 259 → p+z ≥ 102)
    (mid : 260 ≤ u → u ≤ 312 → p+z ≥ 104)
    (big : 313 ≤ u → 3*p+z ≥ 306) : False := by omega
#print axioms transfer
#print axioms heavy
#print axioms forestA
#print axioms forestB
#print axioms lowerMid
#print axioms large
#print axioms total
end S656
