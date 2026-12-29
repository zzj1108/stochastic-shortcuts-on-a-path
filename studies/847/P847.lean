import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S847
def near (x y : Fin 6) : Bool := (x.val+1)%6==y.val || (y.val+1)%6==x.val
theorem opposite : ∀ x y : Fin 6, x ≠ y → near x y=false →
    (∀ z : Fin 6, near x z=true → near y z=false) →
    (x.val+3)%6=y.val := by decide +kernel
theorem code : ∀ i j : Fin 7,
    (∀ q : Fin 7, q ≠ i ↔ q ≠ j) → i=j := by decide +kernel
#print axioms opposite
#print axioms code
end S847
