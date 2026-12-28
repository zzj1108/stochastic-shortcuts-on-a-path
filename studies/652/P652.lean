import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S652
theorem edgeCut (p q a b : Bool) :
    ((p ^^ a ^^ b) ^^ (q ^^ b ^^ a)) = (p ^^ q) := by
  cases p <;> cases q <;> cases a <;> cases b <;> decide

theorem smallSide (n e : Nat) (x : 25*n ≤ e)
    (y : e ≤ 2*126) : n ≤ 10 := by omega

theorem noTwo (s h j : Nat) (a : s ≤ 86)
    (b : h ≥ 47) (c : j ≥ 47) (d : h+j ≤ s+1) :
    False := by omega

theorem long (b s d r : Nat) (h : s ≥ 115)
    (i : d ≤ s-115+6) (j : r ≤ 2*d)
    (l : 3*s ≤ 2*b+2*r) (k : s ≤ b) :
    146 ≤ b := by omega

theorem caseBound (s r b : Nat)
    (small : s ≤ 101 → r ≤ 4) (med : s ≤ 114 → r ≤ 12)
    (large : s ≥ 115 → 146 ≤ b) (lo : s ≥ 87)
    (cost : 3*s ≤ 2*b+2*r) (e : b%2=0) : b ≥ 128 := by omega

theorem rankTwo (m n : Nat) (mpos : 0 < m)
    (e : m%2=0) (h : m ≤ n) (t : 58 ≤ m+n)
    (mild : m*n < 128) : m = 2 ∧ n ≥ 56 := by
  by_cases j : 4 ≤ m
  · have a := Nat.mul_le_mul_left (m-4) (show 4 ≤ n by omega)
    rw [Nat.sub_mul m 4 4, Nat.sub_mul m 4 n] at a
    have r := Nat.mul_le_mul_right n j
    omega
  · omega

theorem fan (b : Nat) (x : 56 ≤ b) (y : b+2 ≤ 57) :
    False := by omega
#print axioms edgeCut
#print axioms smallSide
#print axioms noTwo
#print axioms long
#print axioms caseBound
#print axioms rankTwo
#print axioms fan
end S652
