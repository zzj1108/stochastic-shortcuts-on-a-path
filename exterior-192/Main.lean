import Std
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Exterior192
theorem entryGram (d r c t a b x : Int)
    (cases : (d=1 ∧ r=1 ∧ c=1 ∧ t=1 ∧ a=0 ∧ b=7 ∧ x=42) ∨
      (d=0 ∧ x+b+a=1-r-c+t)) :
    x = 49*d+1-r-c+t-a-b := by omega
theorem exclusive (x a b : Nat) (h : x+a+b=1) :
    (x=1 ∧ a=0 ∧ b=0) ∨ (x=0 ∧ a=1 ∧ b=0) ∨
    (x=0 ∧ a=0 ∧ b=1) := by omega
#print axioms entryGram
#print axioms exclusive
end Exterior192
