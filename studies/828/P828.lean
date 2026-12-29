import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S828
theorem count (i j r w a u : Nat) (p : a*w ≤ 2*i+j)
    (q : u=2*(i+j+r)) (h : 2*i+w ≤ w*w) :
    a*w ≤ u ∧ (2*a+1)*w ≤ u+w*w := by
  rw [Nat.add_mul,Nat.mul_assoc, Nat.one_mul]
  omega
theorem caps : ∀ i : Fin 50,
    let w := i.val
    (125*w ≤ 3054+w*w → w ≤ 33) ∧
    (129*w ≤ 2910+w*w → w ≤ 29) := by decide +kernel
#print axioms count
#print axioms caps
end S828
