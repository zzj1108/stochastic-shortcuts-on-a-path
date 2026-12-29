import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S825
def need (p q b : Nat) :=
  if 57*q ≤ b then 0 else if q ≤ p then 99 else (57*q-b-1)/(q-p)+1
def floorZ (k d T : Nat) :=
  max (need (2*k+d) (min 112 (58+k-d)) (2588+56*k))
      (need (2*(k+d)) (min 114 (58+2*k)) (2588+T+56*(k+d)))
def price (k d T : Nat) := k+d*floorZ k d T
def valid (k d : Nat) : Bool :=
  let x := price k d 2588
  let y := price k d 739
  let z := price k d 539
  decide (d ≤ k →
    (d ≤ 4 → 12*d ≤ x ∧ 12*d ≤ y ∧ 12*d ≤ z) ∧
    (6 ≤ d → 14 ≤ x ∧ 840 ≤ 10*x+50*d ∧
      28 ≤ y ∧ 610 ≤ 10*y+24*d ∧ 32 ≤ z ∧ 540 ≤ 10*z+9*d))
theorem grid : ∀ i : Fin 41, ∀ j : Fin 28,
    valid (2*i.val+2) (2*j.val+2)=true := by decide +kernel
#print axioms grid
end S825
