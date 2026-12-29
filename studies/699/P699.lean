import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S699
theorem leaves (w q lost h : Nat) (size : 2 ≤ w) (lo : 54 ≤ q)
    (small : w ≤ 5) (pair : 2*lost ≤ (w-1)*(w-2))
    (cover : 2*q ≤ h+2*lost+1) : 95 ≤ h := by
  have p := Nat.mul_le_mul (show w-1 ≤ 4 by omega) (show w-2 ≤ 3 by omega)
  omega
theorem cycle (l h t P m : Nat) (size : 270 ≤ l+h)
    (outside : 4*l+9*h+t ≤ 10*P+9*m)
    (inside : 2*l ≤ 6*t+2*m) : 116 ≤ P+m := by omega
theorem small (u h P m : Nat)
    (size : 115 ≤ u) (heavy : 114 ≤ h) (l : h < u)
    (simple : 4*u+6*h ≤ 10*(P+m))
    (one : u=115 → 116 ≤ P+m)
    (two : u=116 → h=114 → 4*u+6*h+4 ≤ 10*(P+m)) :
    116 ≤ P+m := by omega
theorem tail (u w P m : Nat)
    (u0 : 319 ≤ u) (p : u ≤ 10*P+m)
    (cut : u ≤ 408 → w ≤ 8)
    (moment : 101 ≤ w → 6*101*40 ≤ 101*100+12*u)
    (q : 12*u ≤ 30*P+12*w+12*m) : 116 ≤ P+m := by omega
theorem partition (u P m : Nat)
    (a : u ≤ 164 → 116 ≤ P+m)
    (b : 165 ≤ u → u ≤ 220 → 4*u+6*105 ≤ 10*(P+m))
    (c : 221 ≤ u → u ≤ 287 → 4*u+5*95 ≤ 10*(P+m) ∨ 116 ≤ P+m)
    (d : 288 ≤ u → u ≤ 318 → 4*u ≤ 10*(P+m))
    (e : 319 ≤ u → 116 ≤ P+m) : 116 ≤ P+m := by omega
#print axioms leaves
#print axioms cycle
#print axioms small
#print axioms tail
#print axioms partition
end S699
