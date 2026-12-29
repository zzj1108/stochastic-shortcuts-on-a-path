import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S771
theorem cancel (g ag : Bool) (h : g=ag) : (g ^^ ag)=false ∧
    ((!g) ^^ (!ag))=false := by subst ag; cases g <;> decide
theorem matrix (d l g a : Bool) (h : d=(l ^^ g ^^ a)) (p : g=a) :
    d=l := by subst a; subst d; cases g <;> cases l <;> decide
#print axioms cancel
#print axioms matrix
end S771
