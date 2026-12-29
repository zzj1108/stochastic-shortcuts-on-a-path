import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S789
theorem cuts : ∀ i : Fin 1324, 13 ≤ i.val →
    let a := i.val
    let b := 2647-a
    225*((3250-a)*(3250-b)) < 13225*(a*b) := by decide +kernel
theorem prefixSize (a b : Nat) (p : a < 13) (q : b < 13)
    (h : 13 ≤ a+b) : 13 ≤ a+b ∧ a+b ≤ 24 ∧ 13 ≤ 2647-(a+b) := by omega
theorem cover (y z : Nat) (p : y ≤ 603 → z ≤ 12)
    (q : 616 ≤ y+z) : 604 ≤ y := by omega
#print axioms cuts
#print axioms prefixSize
#print axioms cover
end S789
