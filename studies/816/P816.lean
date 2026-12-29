import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S816
theorem contact (q : Nat) (h : q ≠ 1) :
    2*q ≤ q*(q-1)+(if q=2 then 2 else 0) := by
  by_cases c : q ≤ 2
  · have a : q=0 ∨ q=2 := by omega
    rcases a with a|a <;> subst q <;> decide
  · have a := Nat.mul_le_mul_left q (show 2 ≤ q-1 by omega)
    rw [Nat.mul_comm q 2] at a
    omega
theorem twins (u t f I Q E G : Nat)
    (a : Q+E=57*u) (b : G+Q+I+u=u*u)
    (c : 2*E ≤ G+f) (d : f+u ≤ u*t) :
    115*u+I ≤ f+u*u+Q ∧ 116*u+I ≤ u*t+u*u+Q := by omega
#print axioms contact
#print axioms twins
end S816
