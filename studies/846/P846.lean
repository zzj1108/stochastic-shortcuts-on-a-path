import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S846
theorem iterate (u w : Nat) (p : u ≤ 1410) (q : 12*u ≤ 4230+12*w)
    (a : 409 ≤ u → 1600*w ≤ u*w+56*u)
    (b : 319 ≤ u → u ≤ 408 → w ≤ 8) : u ≤ 360 := by
  by_cases h : 409 ≤ u
  · have c := a h
    have d := Nat.mul_le_mul_right w p
    have e : u ≤ 767 := by omega
    have f := Nat.mul_le_mul_right w e
    omega
  · omega
theorem newSet (u v : Nat) (a : u ≤ 360) (b : 8 ≤ v → 388 ≤ u) :
    v ≤ 7 := by omega
#print axioms iterate
#print axioms newSet
end S846
