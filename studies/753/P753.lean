import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S753
theorem read (h d : Bool) : (h ^^ d)=false ↔ h=d := by
  cases h <;> cases d <;> decide
theorem rows {α : Type} (h d : α → Bool) :
    (∀ i, (h i ^^ d i)=false) ↔ h=d := by
  constructor
  · intro a
    exact funext fun i => (read _ _).mp (a i)
  · intro a i
    exact (read _ _).mpr (congrFun a i)
#print axioms read
#print axioms rows
end S753
