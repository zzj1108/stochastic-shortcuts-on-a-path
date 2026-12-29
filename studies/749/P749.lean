import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S749
theorem endgame (u w P m : Nat) (lo : 319 ≤ u)
    (a : u ≤ 10*P+m) (b : 12*u ≤ 30*P+12*m+12*w)
    (c : u ≤ 320 → w ≤ 6) (d : u ≤ 408 → w ≤ 8)
    (e : 409 ≤ u → (1600-u)*w ≤ 56*u) :
    126 ≤ P+m := by
  by_cases h : u ≤ 408
  · omega
  by_cases f : P+m ≤ 125
  · have t := e (by omega)
    have r := Nat.mul_le_mul_right w (show 350 ≤ 1600-u by omega)
    have v := Nat.mul_le_mul_right w (show 1088 ≤ 1600-u by omega)
    omega
  · omega
#print axioms endgame
end S749
