import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S819
theorem force (h p : Bool) (a : (h ^^ p)=true) (b : p=false) :
    h=true := by cases h <;> cases p <;> simp_all
theorem inject (u l b : Nat) (h : l ≤ b)
    (a : 2+2*56+l+b ≤ u) : 114+2*l ≤ u := by omega
#print axioms force
#print axioms inject
end S819
