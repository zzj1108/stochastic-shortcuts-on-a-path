import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S697
theorem external (q h : Nat) (two : 2*h+q ≤ q*q)
    (small : q ≤ 2 → h=0) (touch : q ≠ 1) :
    h+2*q ≤ q*q := by
  by_cases b : q ≤ 2
  · have a := small b
    have c : q=0 ∨ q=2 := by omega
    rcases c with c|c <;> subst q <;> omega
  · have x := Nat.mul_le_mul_left q (show 3 ≤ q by omega)
    rw [Nat.mul_comm q 3] at x
    omega
theorem capacity (u B h i o q : Nat)
    (inside : 2*B ≤ i+2*h) (outside : h+q ≤ o)
    (pairs : i+o+58*u = u*u+q) :
    2*B+58*u ≤ u*u+h := by omega
theorem scan : ∀ u : Fin 116, 102 ≤ u.val →
    u.val*u.val+3450+20 < 146*u.val := by decide +kernel
theorem dense (u B h P m : Nat) (lo : 102 ≤ u) (inner : u ≤ P+m) (rows : B ≤ 30*P+m)
    (deg : 58*u ≤ 2*B) (pos : 2*B+58*u ≤ u*u+h)
    (paid : 30*u+h ≤ 30*(P+m)+m) : 116 ≤ P+m := by
  by_cases b : u < 116
  · have a : u*u+3450+20 < 146*u := scan ⟨u,b⟩ lo
    omega
  · omega
theorem oneLight (B h P m : Nat) (deg : 6614 ≤ 2*B)
    (pos : 2*B+58*115 ≤ 115*115+h)
    (paid : 3432+h ≤ 30*(P+m)+m)
    (rows : B ≤ 30*P+m) : 116 ≤ P+m := by omega
#print axioms external
#print axioms capacity
#print axioms scan
#print axioms dense
#print axioms oneLight
end S697
