import Std
namespace Study306
theorem decode (bit noise : Nat) (b : bit≤1) (e : noise≤7) :
  (8 ≤ 49*bit+noise ↔ bit=1) := by omega
theorem robust (bit noise err : Int) (a : 0≤bit) (b : bit≤1)
 (c : 0≤noise) (d : noise≤7) (l : -20≤err) (u : err≤20) :
 (28 ≤ 49*bit+noise+err ↔ bit=1) := by omega
#print axioms decode
#print axioms robust
end Study306
