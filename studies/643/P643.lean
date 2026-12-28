import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S643
def colors (i : Nat) := i % 3
theorem period (i : Nat) : colors (i + 3) = colors i := by
  unfold colors
  omega
theorem noFourReturn (i : Nat) : colors (i + 4) ≠ colors i := by
  unfold colors
  omega
theorem seamBudget (edges seams : Nat) (h : edges ≤ 4)
    (spacing : 2 * seams ≤ edges) (pos : seams > 0)
    (returning : seams ≠ 1) : seams = 2 ∧ edges = 4 := by omega
theorem twoSeamsImpossible {C : Type} (track : C) (p q : C)
    (hp : p = track) (hq : q = track) (step : p ≠ q) : False :=
  step (hp.trans hq.symm)
theorem normalTwo (x y z : Bool)
    (h : x = true ∧ y = true ∧ z = true)
    : (x ^^ y ^^ z) = true := by simp [h.1,h.2.1,h.2.2]
theorem counts (k n m : Nat) (v : n = 5 + 12*k)
    (e : m = 4 + 12*k + 6*k + 12*k) :
    n = 5 + 12*k ∧ m = 4 + 30*k ∧ 2*m = 4 + 4*(1+3*k) + 12*k*4 := by omega
theorem localRoom (k : Nat) (leaves : 3*k ≤ 56)
    (pos : k ≥ 2) : 29 ≤ 5+12*k ∧ 5+12*k ≤ 221 := by omega
#print axioms period
#print axioms noFourReturn
#print axioms seamBudget
#print axioms twoSeamsImpossible
#print axioms normalTwo
#print axioms counts
#print axioms localRoom
end S643
