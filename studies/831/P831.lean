import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S831
theorem zeroPrice (k d : Nat) (h : d ≤ k) :
    min (2*(k+d)) 114 ≤ 2*k+58 := by omega
theorem low : ∀ i j : Fin 57, let k := i.val
    let r := j.val
    r+1 ≤ k → 2914+56*k ≤ 114*(57-r)+2*k*r := by decide +kernel
theorem high (k : Nat) (a : k ≤ 62) :
    2910+56*k < 57*114 := by omega
#print axioms zeroPrice
#print axioms low
#print axioms high
end S831
