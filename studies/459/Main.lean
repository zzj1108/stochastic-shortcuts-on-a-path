import Std
namespace Study459

theorem cost (e h d y : Nat) (account : d+5*y=12*e) (cap : e≤d+h)
    (p : h=0 ∨ (e=53 ∧ h≤5) ∨ (e=52 ∧ h≤4) ∨ (e=51 ∧ h≤3) ∨
         (e=50 ∧ h≤2) ∨ (e=49 ∧ h≤1)) : 26*e+265*h≤53*d := by
  rcases p with t|t|t|t|t|t <;> omega
theorem cancel (S U A B T h : Nat) (x : 25*S≤A+T) (r : T≤5*h)
    (y : 26*U+265*h≤53*B) : 1325*S+26*U≤53*(A+B) := by omega
theorem global (P H S U D : Nat) (a : 55*S+U=12*P)
    (b : D+6300*H=144*P) (c : 1325*S+26*U≤53*D) :
    5775*H≤127*P := by omega

-- audit
#print axioms cost
#print axioms cancel
#print axioms global
end Study459
