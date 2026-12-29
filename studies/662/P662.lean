import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S662
def sqCost (w d : Nat) := (58-w-d)*(59-2*w)+(w-1)
def excess (w : Nat) := 924-30*w
def test (w d : Nat) :=
  decide (excess w < sqCost w d ∨ excess w < d*(1+d*d))
theorem rangeCheck : ∀ i : Fin 28, ∀ j : Fin 6,
    test (i.val+1) (j.val+1) = true := by decide +kernel
theorem highMin (d : Nat) (h : d ≥ 7) :
    350 ≤ d*(1+d*d) := by
  have a := Nat.mul_le_mul h h
  exact Nat.mul_le_mul h (Nat.add_le_add_left a 1)
theorem bigBudget : ∀ i : Fin 19, min 462 (excess (i.val+1)) <
    sqCost (i.val+1) i.val := by decide +kernel
theorem lowCover (k l b : Nat) (x : k ≤ 28) (y : l ≤ 28)
    (bound : b ≤ 462) (test1 : (58-k)*(58-l)+l ≤ 2*b) : False := by
  have a := Nat.mul_le_mul_right (58-l) (show 30 ≤ 58-k by omega)
  omega
theorem sizeCover (w b s : Nat) (a : 30*w+s ≤ 2*b)
    (j : 116 ≤ 2*w+s) (h : b ≤ 462) : w ≤ 28 := by omega
theorem angles (h b w s : Nat) (a : 2*h ≤ s)
    (j : 30*w+s ≤ 2*b) (c : b ≤ 462) : 2*h ≤ 924-30*w := by omega
theorem packing (d z q : Nat) (x : 1+d*d ≤ z)
    (y : d*z ≤ q) : d*(1+d*d) ≤ q := Nat.le_trans (Nat.mul_le_mul_left d x) y
#print axioms rangeCheck
#print axioms highMin
#print axioms bigBudget
#print axioms lowCover
#print axioms sizeCover
#print axioms angles
#print axioms packing
end S662
