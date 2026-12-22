import Std
namespace Study514

theorem palette (p q h : Nat) (a : p≤1 ∧ q≤1) (e : p+q=h+1) :
    (p=1 ∨ q=1) ∧ (h=1 ↔ p=1 ∧ q=1) := by omega
theorem size (m : Nat) (a : 56+m≤3192) : m<56*1485 := by omega
theorem sheet (k m : Nat) (a : m=3080*k) (b : 0<m) (c : m≤3136) :
    k=1 ∧ m=3080 := by omega

-- audit
#print axioms palette
#print axioms size
#print axioms sheet
end Study514
