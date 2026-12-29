import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S758
theorem witnesses (z l u r : Nat) (p : l=1+z+2*u+r) :
    z < l ∧ (l=z+1 ↔ u=0 ∧ r=0) := by omega
theorem separate {α : Type} (f : α → α) (u v b : α)
    (x : f b=u) (y : f b=v) : u=v := x.symm.trans y
#print axioms witnesses
#print axioms separate
end S758
