import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S827
def need (p q b : Nat) :=
  if 57*q ≤ b then 0 else if q ≤ p then 99 else (57*q-b-1)/(q-p)+1
def floorZ (k d T : Nat) :=
  max (need (2*k+d) (min 112 (58+k-d)) (2588+56*k))
      (need (2*(k+d)) (min 114 (58+2*k)) (2588+T+56*(k+d)))
def f (z : Nat) := z+1-z%2
theorem costs : ∀ i j : Fin 30,
    let k := 2*i.val+2
    let d := 2*j.val+2
    let z := floorZ k d 466
    d ≤ k → k+d < 62 → k+2 ≤ z+d ∧ 24 ≤ 2*z+d ∧ 26 ≤ 2*f z+d := by
  decide +kernel
theorem mono (x y : Nat) (p : x ≤ y) : f x ≤ f y := by unfold f; omega
theorem cover (k d z a b r : Nat) (x : k+2 ≤ z+d) (y : a+2 ≤ r+b)
    (p : z+b ≤ a+1) (q : r+d ≤ k+1) : False := by omega
#print axioms costs
#print axioms mono
#print axioms cover
end S827
