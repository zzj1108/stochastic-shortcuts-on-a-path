import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S737
theorem light (F r : Nat) (h : 57 ≤ F+r) : 53 ≤ F+(r-4) := by omega
theorem centre (F k : Nat) (h : 57 ≤ F+k) : 53 ≤ F+(k-4) := by omega
theorem aggregate (F x j k v u t : Nat) (a : x+j=600)
    (b : 53*x ≤ F+u+v) (h : u+(k-3)*j ≤ t) :
    53*x + (k-3)*600 ≤ F+v+t+(k-3)*x := by
  rw [← a, Nat.mul_add]
  omega
#print axioms light
#print axioms centre
#print axioms aggregate
end S737
