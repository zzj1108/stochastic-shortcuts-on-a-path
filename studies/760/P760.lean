import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S760
def test (i j : Nat) : Bool :=
  let d := 2*i
  decide (894+3*d*j ≤ 56*d+58*j →
    (d ≤ 10 → 12 ≤ j) ∧ (d=12 → 11 ≤ j) ∧ (d=14 → 7 ≤ j))
theorem grid : ∀ i : Fin 29, ∀ j : Fin 58, test i.val j.val=true := by decide +kernel
theorem oddCharge (n z : Nat) (a : 12 ≤ z) (b : z ≤ n) (c : n%2=1) :
    13 ≤ n := by omega
#print axioms grid
#print axioms oddCharge
end S760
