import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S745
def cap (q : Nat) := q*((q-1)/2)
def bonus (q : Nat) := if 56 ≤ q then 9024 else 0
theorem grid : ∀ i : Fin 58,
    10*min (cap i.val) 30+bonus i.val ≤ 3*(i.val*(i.val-1))+84 := by decide +kernel
theorem envelope (q e t z : Nat) (r : q ≤ 57)
    (a : e ≤ cap q) (b : e ≤ 3*t+z) :
    10*e+bonus q ≤ 3*(q*(q-1))+84+30*(t-10)+10*z := by
  have h := grid ⟨q,by omega⟩
  dsimp only at h
  omega
#print axioms grid
#print axioms envelope
end S745
