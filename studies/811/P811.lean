import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S811
theorem toggle (a b : Bool) : ((a ^^ b) ^^ b)=a := by
  cases a <;> cases b <;> decide
theorem transfer (h m z F P : Nat) (a : h ≤ m+z) (b : m ≤ h+z)
    (c : z ≤ 20*P) (d : m ≤ F) :
    h ≤ F+20*P ∧ m ≤ h+20*P ∧ h ≤ m+20*P := by omega
#print axioms toggle
#print axioms transfer
end S811
