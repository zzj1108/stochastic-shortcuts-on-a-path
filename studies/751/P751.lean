import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S751
theorem project (h a b f j : Bool) (z : j=false) :
    ((h ^^ a ^^ b)=f) ↔ ((a ^^ j)=(h ^^ b ^^ f)) := by
  subst j
  cases h <;> cases a <;> cases b <;> cases f <;> decide
theorem inverse (h t : Bool) : (h ^^ t ^^ t)=h := by
  cases h <;> cases t <;> decide
#print axioms project
#print axioms inverse
end S751
